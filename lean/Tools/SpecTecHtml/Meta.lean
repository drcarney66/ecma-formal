module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Print
public import Tools.SpecTecHtml.HtmlScan
public import Std.Data.TreeMap
public import Std.Data.TreeSet

@[expose] public section

namespace Tools.SpecTecHtml

open Tools.SpecTec
open Tools.SpecTec.Print (escStr)

structure ItemKey where
  clause : String
  idx : Nat
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

def ItemKey.new (clause : String) (idx : Nat) : ItemKey :=
  { clause, idx }

def ItemKey.fmtRef (self : ItemKey) : String :=
  if self.idx == 0 then s!"@{self.clause}"
  else s!"@{self.clause}#{self.idx}"

def ItemKey.parseRef (s : String) : Except String ItemKey := do
  let some rest := stripPrefix? s "@"
    | throw s!"expected `@clause` ref, got {rustDebugStr s}"
  if let some (c, iStr) := rsplitOnce? rest "#" then
    let some idx := iStr.toNat?
      | throw s!"bad index in {rustDebugStr s}: invalid digit"
    return { clause := c, idx }
  else
    return { clause := rest, idx := 0 }

def parseHexNat? (s : String) : Option Nat := Id.run do
  if s.isEmpty then
    return none
  let mut acc := 0
  for c in s.toList do
    let d? :=
      if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
      else none
    match d? with
    | some d => acc := acc * 16 + d
    | none => return none
  return some acc

def isValidUnicodeScalar (code : Nat) : Bool :=
  code ≤ 0x10FFFF && !(0xD800 ≤ code && code ≤ 0xDFFF)

partial def unescStr (raw : String) : Except String String := do
  let some inner := (stripPrefix? raw "\"").bind (stripSuffix? · "\"")
    | throw s!"expected quoted string, got {rustDebugStr raw}"
  let rec go (cs : List Char) (acc : List Char) : Except String String :=
    match cs with
    | [] => .ok (String.ofList acc.reverse)
    | '\\' :: rest =>
      match rest with
      | '\\' :: tl => go tl ('\\' :: acc)
      | '"' :: tl => go tl ('"' :: acc)
      | 'n' :: tl => go tl ('\n' :: acc)
      | 'r' :: tl => go tl ('\r' :: acc)
      | 't' :: tl => go tl ('\t' :: acc)
      | 'u' :: '{' :: tl =>
        let rec readHex (xs : List Char) (hacc : List Char) : List Char × List Char :=
          match xs with
          | [] => (hacc.reverse, [])
          | '}' :: r => (hacc.reverse, r)
          | c :: r => readHex r (c :: hacc)
        let (hexChars, after) := readHex tl []
        let hex := String.ofList hexChars
        match parseHexNat? hex with
        | none => .error s!"bad hex escape in {rustDebugStr raw}: invalid hex"
        | some code =>
          if isValidUnicodeScalar code then
            go after (Char.ofNat code :: acc)
          else
            .error s!"invalid codepoint 0x{natToHexLower code}"
      | 'u' :: _ => .error s!"bad \\u escape in {rustDebugStr raw}"
      | c :: _ => .error s!"unknown escape \\{c} in {rustDebugStr raw}"
      | [] => .error s!"dangling backslash in {rustDebugStr raw}"
    | ch :: rest => go rest (ch :: acc)
  go inner.toList []

def readBlockLines (lines : Array String) (startPos : Nat) : Except String (String × Nat) := Id.run do
  let mut pos := startPos
  let mut buf : Array String := #[]
  while pos < lines.size do
    let ln := lines[pos]!
    if ln.startsWith "@@" then
      break
    let some body := stripPrefix? ln "| "
      | return .error s!"line {pos + 1}: expected `| ` prefix inside block, got {rustDebugStr ln}"
    buf := buf.push body
    pos := pos + 1
  return .ok ("\n".intercalate buf.toList, pos)

def pushBlockLines (chunks : Array String) (text : String) : Array String := Id.run do
  let mut out := chunks
  for ln in text.splitOn "\n" do
    out := out.push s!"| {ln}\n"
  return out

-- ============================================================================
-- 1. call-templates.txt
-- ============================================================================

structure PhTemplate where
  id : String
  kind : String
  isPred : Bool
  subject : Option String
  params : List String
  pattern : String
  deriving Repr, BEq, Inhabited

structure PrimTemplate where
  name : String
  kind : String
  pattern : String
  deriving Repr, BEq, Inhabited

structure CallTemplates where
  phs : Std.TreeMap String PhTemplate := {}
  prims : Std.TreeMap String PrimTemplate := {}
  deriving Inhabited

def CallTemplates.load (path : System.FilePath) : IO (Except String CallTemplates) := do
  if !(← path.pathExists) then
    return .ok {}
  let src ← try
    IO.FS.readFile path
  catch e =>
    return .error s!"{path}: {e}"
  return Id.run do
    let mut out : CallTemplates := {}
    let lines := rustLines src
    for lno in [0:lines.size] do
      let ln := trimStr lines[lno]!
      if ln.isEmpty || ln.startsWith "#" then
        continue
      if let some rest := stripPrefix? ln "ph " then
        let some (head, patQ) := splitOnce? rest " => "
          | return .error s!"{path}:{lno + 1}: missing ` => `"
        let parts := splitWhitespace head
        if parts.size != 3 then
          return .error s!"{path}:{lno + 1}: malformed ph line"
        let id := (stripPrefix? parts[0]! "@").getD parts[0]!
        let (isPred, subject) := match stripPrefix? parts[1]! "pred:" with
          | some s => (true, if s == "-" then none else some s)
          | none => (false, none)
        let kind := parts[1]!
        let some pInner := (stripPrefix? parts[2]! "(").bind (stripSuffix? · ")")
          | return .error s!"{path}:{lno + 1}: expected (params)"
        let params := if pInner.isEmpty then [] else pInner.splitOn ","
        let pattern ← match unescStr patQ with
          | .ok p => pure p
          | .error e => return .error e
        out := { out with phs := out.phs.insert id { id, kind, isPred, subject, params, pattern } }
      else if let some rest := stripPrefix? ln "prim " then
        let some (head, patQ) := splitOnce? rest " => "
          | return .error s!"{path}:{lno + 1}: missing ` => `"
        let some (nameQ, kind) := rsplitOnce? head " "
          | return .error s!"{path}:{lno + 1}: expected `prim \"Name\" kind => ...`"
        let name ← match unescStr nameQ with
          | .ok n => pure n
          | .error e => return .error e
        let pattern ← match unescStr patQ with
          | .ok p => pure p
          | .error e => return .error e
        out := { out with prims := out.prims.insert name { name, kind, pattern } }
      else
        return .error s!"{path}:{lno + 1}: unknown entry {rustDebugStr ln}"
    return .ok out

def CallTemplates.save (self : CallTemplates) (path : System.FilePath) : IO (Except String Unit) := do
  let text := Id.run do
    let mut chunks : Array String := #["# Name-keyed SpecTec @ph-* and $Prim ecmarkdown phrase templates\n\n"]
    for (_, t) in self.phs do
      let paramsStr := ",".intercalate t.params
      chunks := chunks.push s!"ph @{t.id} {t.kind} ({paramsStr}) => {escStr t.pattern}\n"
    if !self.prims.isEmpty then
      chunks := chunks.push "\n"
      for (_, p) in self.prims do
        chunks := chunks.push s!"prim {escStr p.name} {p.kind} => {escStr p.pattern}\n"
    return String.join chunks.toList
  try
    IO.FS.writeFile path text
    return .ok ()
  catch e =>
    return .error s!"{path}: {e}"

-- ============================================================================
-- 2. grammar-meta.txt
-- ============================================================================

structure BlockLayout where
  key : ItemKey
  grammar : GrammarId
  indent : Nat
  fmtIgnore : Array Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure RuleOverride where
  key : ItemKey
  grammar : GrammarId
  lhs : String
  spectecRule : String
  htmlRule : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure GrammarMeta where
  blocks : Std.TreeMap ItemKey BlockLayout := {}
  spectecOnlyBlocks : Std.TreeMap ItemKey GrammarId := {}
  overrides : Std.TreeMap (ItemKey × String) RuleOverride := {}
  deriving Inhabited

def GrammarMeta.load (path : System.FilePath) : IO (Except String GrammarMeta) := do
  if !(← path.pathExists) then
    return .ok {}
  let src ← try
    IO.FS.readFile path
  catch e =>
    return .error s!"{path}: {e}"
  return Id.run do
    let mut out : GrammarMeta := {}
    let lines := rustLines src
    let mut i := 0
    while i < lines.size do
      let ln := trimStr lines[i]!
      i := i + 1
      if ln.isEmpty || ln.startsWith "#" then
        continue
      if let some rest := stripPrefix? ln "block " then
        let parts := splitWhitespace rest
        if parts.size < 3 then
          return .error s!"{path}:{i}: malformed block line"
        let key ← match ItemKey.parseRef parts[0]! with
          | .ok k => pure k
          | .error e => return .error e
        let grammar ← match GrammarId.parse parts[1]! with
          | .ok g => pure g
          | .error e => return .error e
        let some indent := (stripPrefix? parts[2]! "indent=").bind (·.toNat?)
          | return .error s!"{path}:{i}: bad indent"
        let mut fmtIgnore : Array Nat := #[]
        if parts.size > 3 then
          let some listStr := stripPrefix? parts[3]! "fmt_ignore="
            | return .error s!"{path}:{i}: bad fmt_ignore"
          for s in listStr.splitOn "," do
            if !s.isEmpty then
              let some n := s.toNat?
                | return .error s!"{path}:{i}: invalid fmt_ignore index `{s}`"
              fmtIgnore := fmtIgnore.push n
        out := { out with blocks := out.blocks.insert key { key, grammar, indent, fmtIgnore } }
      else if let some rest := stripPrefix? ln "spectec_only_block " then
        let parts := splitWhitespace rest
        if parts.size != 2 then
          return .error s!"{path}:{i}: malformed spectec_only_block"
        let key ← match ItemKey.parseRef parts[0]! with
          | .ok k => pure k
          | .error e => return .error e
        let grammar ← match GrammarId.parse parts[1]! with
          | .ok g => pure g
          | .error e => return .error e
        out := { out with spectecOnlyBlocks := out.spectecOnlyBlocks.insert key grammar }
      else if let some rest := stripPrefix? ln "@@rule_override " then
        let parts := splitWhitespace rest
        if parts.size != 3 then
          return .error s!"{path}:{i}: malformed @@rule_override"
        let key ← match ItemKey.parseRef parts[0]! with
          | .ok k => pure k
          | .error e => return .error e
        let grammar ← match GrammarId.parse parts[1]! with
          | .ok g => pure g
          | .error e => return .error e
        let some lhs := (stripPrefix? parts[2]! "|").bind (stripSuffix? · "|")
          | return .error s!"{path}:{i}: expected |LHS|"
        if i ≥ lines.size || trimStr lines[i]! != "@@spectec" then
          return .error s!"{path}:{i + 1}: expected @@spectec"
        i := i + 1
        let (spectecRule, i1) ← match readBlockLines lines i with
          | .ok res => pure res
          | .error e => return .error e
        i := i1
        if i ≥ lines.size || trimStr lines[i]! != "@@html" then
          return .error s!"{path}:{i + 1}: expected @@html"
        i := i + 1
        let (htmlRule, i2) ← match readBlockLines lines i with
          | .ok res => pure res
          | .error e => return .error e
        i := i2
        if i ≥ lines.size || trimStr lines[i]! != "@@end" then
          return .error s!"{path}:{i + 1}: expected @@end"
        i := i + 1
        out := { out with overrides := out.overrides.insert (key, lhs) { key, grammar, lhs, spectecRule, htmlRule } }
      else
        return .error s!"{path}:{i}: unknown directive {rustDebugStr ln}"
    return .ok out

def GrammarMeta.save (self : GrammarMeta) (path : System.FilePath) : IO (Except String Unit) := do
  let text := Id.run do
    let mut chunks : Array String := #["# Grammar definition block layout & errata rule overrides\n\n"]
    for (_, b) in self.blocks do
      let fi :=
        if b.fmtIgnore.isEmpty then ""
        else " fmt_ignore=" ++ ",".intercalate (b.fmtIgnore.toList.map toString)
      chunks := chunks.push s!"block {b.key.fmtRef} {b.grammar.asStr} indent={b.indent}{fi}\n"
    if !self.spectecOnlyBlocks.isEmpty then
      chunks := chunks.push "\n"
      for (k, g) in self.spectecOnlyBlocks do
        chunks := chunks.push s!"spectec_only_block {k.fmtRef} {g.asStr}\n"
    if !self.overrides.isEmpty then
      chunks := chunks.push "\n"
      for (_, ov) in self.overrides do
        chunks := chunks.push s!"@@rule_override {ov.key.fmtRef} {ov.grammar.asStr} |{ov.lhs}|\n"
        chunks := chunks.push "@@spectec\n"
        chunks := pushBlockLines chunks ov.spectecRule
        chunks := chunks.push "@@html\n"
        chunks := pushBlockLines chunks ov.htmlRule
        chunks := chunks.push "@@end\n\n"
    return String.join chunks.toList
  try
    IO.FS.writeFile path text
    return .ok ()
  catch e =>
    return .error s!"{path}: {e}"

-- ============================================================================
-- 3. item-meta.txt
-- ============================================================================

inductive ItemKindMeta where
  | alg (base close : Nat)
  | row (base close : Nat)
  | eq (indent : Nat)
  | early (indent : Nat) (layout : String)
  | twin (of_ : ItemKey)
  | tmpl (param : String) (base close : Nat)
  | tmplInst
  | spectecOnlyDef
  | spectecOnlyRow
  deriving Repr, BEq, DecidableEq, Inhabited

structure ItemMeta where
  items : Std.TreeMap (String × ItemKey) ItemKindMeta := {}
  deriving Inhabited

def ItemMeta.load (path : System.FilePath) : IO (Except String ItemMeta) := do
  if !(← path.pathExists) then
    return .ok {}
  let src ← try
    IO.FS.readFile path
  catch e =>
    return .error s!"{path}: {e}"
  return Id.run do
    let mut out : ItemMeta := {}
    let lines := rustLines src
    for lno in [0:lines.size] do
      let ln := trimStr lines[lno]!
      if ln.isEmpty || ln.startsWith "#" then
        continue
      let ps := splitWhitespace ln
      let mkErr := fun (msg : String) => s!"{path}:{lno + 1}: {msg}"
      if ps.size < 2 then
        return .error (mkErr "too few fields")
      let key ← match ItemKey.parseRef ps[1]! with
        | .ok k => pure k
        | .error e => return .error e
      let getAt? := fun (idx : Nat) => if idx < ps.size then some ps[idx]! else none
      let val ← match ps[0]! with
        | "alg" =>
          let some base := (getAt? 2).bind (stripPrefix? · "base=") |>.bind (·.toNat?)
            | return .error (mkErr "bad base")
          let some close := (getAt? 3).bind (stripPrefix? · "close=") |>.bind (·.toNat?)
            | return .error (mkErr "bad close")
          pure (ItemKindMeta.alg base close)
        | "row" =>
          let some base := (getAt? 2).bind (stripPrefix? · "base=") |>.bind (·.toNat?)
            | return .error (mkErr "bad base")
          let some close := (getAt? 3).bind (stripPrefix? · "close=") |>.bind (·.toNat?)
            | return .error (mkErr "bad close")
          pure (ItemKindMeta.row base close)
        | "eq" =>
          let some indent := (getAt? 2).bind (stripPrefix? · "indent=") |>.bind (·.toNat?)
            | return .error (mkErr "bad indent")
          pure (ItemKindMeta.eq indent)
        | "early" =>
          let some indent := (getAt? 2).bind (stripPrefix? · "indent=") |>.bind (·.toNat?)
            | return .error (mkErr "bad indent")
          let some layout := (getAt? 3).bind (stripPrefix? · "layout=")
            | return .error (mkErr "bad layout")
          pure (ItemKindMeta.early indent layout)
        | "twin" =>
          let some ofS := (getAt? 2).bind (stripPrefix? · "of=")
            | return .error (mkErr "bad of=")
          let ofKey ← match ItemKey.parseRef ofS with
            | .ok ok => pure ok
            | .error e => return .error e
          pure (ItemKindMeta.twin ofKey)
        | "tmpl" =>
          let some param := (getAt? 2).bind (stripPrefix? · "param=")
            | return .error (mkErr "bad param=")
          let some base := (getAt? 3).bind (stripPrefix? · "base=") |>.bind (·.toNat?)
            | return .error (mkErr "bad base")
          let some close := (getAt? 4).bind (stripPrefix? · "close=") |>.bind (·.toNat?)
            | return .error (mkErr "bad close")
          pure (ItemKindMeta.tmpl param base close)
        | "tmpl_inst" => pure ItemKindMeta.tmplInst
        | "spectec_only_def" => pure ItemKindMeta.spectecOnlyDef
        | "spectec_only_row" => pure ItemKindMeta.spectecOnlyRow
        | other => return .error (mkErr s!"unknown tag {other}")
      out := { items := out.items.insert (ps[0]!, key) val }
    return .ok out

def ItemMeta.save (self : ItemMeta) (path : System.FilePath) : IO (Except String Unit) := do
  let text := Id.run do
    let mut chunks : Array String := #["# Keyed item metadata linking spec/spectec items and spec.html slots\n\n"]
    for ((tag, key), val) in self.items do
      let line := match val with
        | .alg base close => s!"{tag} {key.fmtRef} base={base} close={close}\n"
        | .row base close => s!"{tag} {key.fmtRef} base={base} close={close}\n"
        | .eq indent => s!"{tag} {key.fmtRef} indent={indent}\n"
        | .early indent layout => s!"{tag} {key.fmtRef} indent={indent} layout={layout}\n"
        | .twin of_ => s!"{tag} {key.fmtRef} of={of_.fmtRef}\n"
        | .tmpl param base close => s!"{tag} {key.fmtRef} param={param} base={base} close={close}\n"
        | .tmplInst | .spectecOnlyDef | .spectecOnlyRow => s!"{tag} {key.fmtRef}\n"
      chunks := chunks.push line
    return String.join chunks.toList
  try
    IO.FS.writeFile path text
    return .ok ()
  catch e =>
    return .error s!"{path}: {e}"

-- ============================================================================
-- 4. step-patches.txt
-- ============================================================================

structure StepPatch where
  kind : String
  key : ItemKey
  path : String
  spectec : String
  html : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure StepAttr where
  kind : String
  key : ItemKey
  path : String
  attrs : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure StepCont where
  kind : String
  key : ItemKey
  path : String
  cont : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure StepPatches where
  attrs : Std.TreeMap (String × ItemKey × String) StepAttr := {}
  conts : Std.TreeMap (String × ItemKey × String) StepCont := {}
  patches : Std.TreeMap (String × ItemKey × String) StepPatch := {}
  deriving Inhabited

def splitN4Space (s : String) : Option (String × String × String × String) := do
  let (p1, r1) ← splitOnce? s " "
  let (p2, r2) ← splitOnce? r1 " "
  let (p3, p4) ← splitOnce? r2 " "
  some (p1, p2, p3, p4)

def StepPatches.load (path : System.FilePath) : IO (Except String StepPatches) := do
  if !(← path.pathExists) then
    return .ok {}
  let src ← try
    IO.FS.readFile path
  catch e =>
    return .error s!"{path}: {e}"
  return Id.run do
    let mut out : StepPatches := {}
    let lines := rustLines src
    let mut i := 0
    while i < lines.size do
      let ln := trimStr lines[i]!
      i := i + 1
      if ln.isEmpty || ln.startsWith "#" then
        continue
      if let some rest := stripPrefix? ln "attr " then
        let some (kind, keyStr, spath, attrQ) := splitN4Space rest
          | return .error "bad attr"
        let key ← match ItemKey.parseRef keyStr with
          | .ok k => pure k
          | .error e => return .error e
        let attrs ← match unescStr attrQ with
          | .ok a => pure a
          | .error e => return .error e
        out := { out with attrs := out.attrs.insert (kind, key, spath) { kind, key, path := spath, attrs } }
      else if let some rest := stripPrefix? ln "@@cont " then
        let parts := splitWhitespace rest
        if parts.size != 3 then
          return .error s!"{path}:{i}: malformed @@cont"
        let kind := parts[0]!
        let key ← match ItemKey.parseRef parts[1]! with
          | .ok k => pure k
          | .error e => return .error e
        let spath := parts[2]!
        let (cont, i1) ← match readBlockLines lines i with
          | .ok res => pure res
          | .error e => return .error e
        i := i1
        if i ≥ lines.size || trimStr lines[i]! != "@@end" then
          return .error s!"{path}:{i + 1}: expected @@end"
        i := i + 1
        out := { out with conts := out.conts.insert (kind, key, spath) { kind, key, path := spath, cont } }
      else if let some rest := stripPrefix? ln "@@patch " then
        let parts := splitWhitespace rest
        if parts.size != 3 then
          return .error s!"{path}:{i}: malformed @@patch"
        let kind := parts[0]!
        let key ← match ItemKey.parseRef parts[1]! with
          | .ok k => pure k
          | .error e => return .error e
        let ppath := parts[2]!
        if i ≥ lines.size || trimStr lines[i]! != "@@spectec" then
          return .error s!"{path}:{i + 1}: expected @@spectec"
        i := i + 1
        let (spectec, i1) ← match readBlockLines lines i with
          | .ok res => pure res
          | .error e => return .error e
        i := i1
        if i ≥ lines.size || trimStr lines[i]! != "@@html" then
          return .error s!"{path}:{i + 1}: expected @@html"
        i := i + 1
        let (html, i2) ← match readBlockLines lines i with
          | .ok res => pure res
          | .error e => return .error e
        i := i2
        if i ≥ lines.size || trimStr lines[i]! != "@@end" then
          return .error s!"{path}:{i + 1}: expected @@end"
        i := i + 1
        out := { out with patches := out.patches.insert (kind, key, ppath) { kind, key, path := ppath, spectec, html } }
      else
        return .error s!"{path}:{i}: unknown entry {rustDebugStr ln}"
    return .ok out

def StepPatches.save (self : StepPatches) (path : System.FilePath) : IO (Except String Unit) := do
  let text := Id.run do
    let mut chunks : Array String := #["# Step attributes, continuation lines, and bidirectional AST<->HTML patches\n\n"]
    for (_, a) in self.attrs do
      chunks := chunks.push s!"attr {a.kind} {a.key.fmtRef} {a.path} {escStr a.attrs}\n"
    if !self.attrs.isEmpty && (!self.conts.isEmpty || !self.patches.isEmpty) then
      chunks := chunks.push "\n"
    for (_, c) in self.conts do
      chunks := chunks.push s!"@@cont {c.kind} {c.key.fmtRef} {c.path}\n"
      chunks := pushBlockLines chunks c.cont
      chunks := chunks.push "@@end\n"
    if !self.conts.isEmpty && !self.patches.isEmpty then
      chunks := chunks.push "\n"
    for (_, p) in self.patches do
      chunks := chunks.push s!"@@patch {p.kind} {p.key.fmtRef} {p.path}\n"
      chunks := chunks.push "@@spectec\n"
      chunks := pushBlockLines chunks p.spectec
      chunks := chunks.push "@@html\n"
      chunks := pushBlockLines chunks p.html
      chunks := chunks.push "@@end\n\n"
    return String.join chunks.toList
  try
    IO.FS.writeFile path text
    return .ok ()
  catch e =>
    return .error s!"{path}: {e}"

def checkAllUsed [Ord α] [Repr α] (defined used : Std.TreeSet α) (what : String) : Except String Unit := Id.run do
  let mut count := 0
  let mut first10 : Array α := #[]
  for x in defined do
    if !used.contains x then
      count := count + 1
      if first10.size < 10 then
        first10 := first10.push x
  if count > 0 then
    return .error s!"{count} unused {what} metadata entries (first: {reprStr first10.toList})"
  return .ok ()

end Tools.SpecTecHtml
