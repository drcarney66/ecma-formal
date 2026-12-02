module

public import Std.Data.TreeMap
public import Std.Data.TreeSet

@[expose] public section

namespace Tools.SpecTecHtml

scoped instance [Ord α] [Ord β] : Ord (α × β) := lexOrd

-- ============================================================================
-- Low-level UTF-8 byte & string utilities (1-to-1 with Rust `&str` semantics)
-- ============================================================================

def isAsciiWsByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D || b == 0x0C

def isAsciiAlnum (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def isAsciiControl (c : Char) : Bool :=
  c.toNat < 0x20 || c.toNat == 0x7F

def isAsciiChar (c : Char) : Bool :=
  c.toNat < 0x80

def repeatSpaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

def stripPrefix? (s pre : String) : Option String :=
  (s.dropPrefix? pre).map (·.toString)

def stripSuffix? (s suf : String) : Option String :=
  (s.dropSuffix? suf).map (·.toString)

def trimStr (s : String) : String :=
  s.trimAscii.toString

def trimStartStr (s : String) : String :=
  s.trimAsciiStart.toString

def trimEndStr (s : String) : String :=
  s.trimAsciiEnd.toString

def bytesEqAt (b : ByteArray) (pos : Nat) (pat : ByteArray) : Bool := Id.run do
  if pos + pat.size > b.size then
    return false
  for k in [0:pat.size] do
    if b[pos + k]! != pat[k]! then
      return false
  return true

def findByteFrom (b : ByteArray) (fromPos endPos : Nat) (target : UInt8) : Option Nat := Id.run do
  let lim := Nat.min endPos b.size
  let mut k := fromPos
  while k < lim do
    if b[k]! == target then
      return some k
    k := k + 1
  return none

def rfindByteBefore (b : ByteArray) (lo hi : Nat) (target : UInt8) : Option Nat := Id.run do
  let lim := Nat.min hi b.size
  if lim ≤ lo then
    return none
  let mut k := lim
  while k > lo do
    k := k - 1
    if b[k]! == target then
      return some k
  return none

def findBytesIn (b : ByteArray) (fromPos endPos : Nat) (pat : ByteArray) : Option Nat := Id.run do
  let lim := Nat.min endPos b.size
  if pat.size == 0 then
    return if fromPos ≤ lim then some fromPos else none
  if lim < pat.size then
    return none
  let maxStart := lim - pat.size
  let b0 := pat[0]!
  let mut k := fromPos
  while k ≤ maxStart do
    if b[k]! == b0 && bytesEqAt b k pat then
      return some k
    k := k + 1
  return none

def rfindBytesIn (b : ByteArray) (lo hi : Nat) (pat : ByteArray) : Option Nat := Id.run do
  let lim := Nat.min hi b.size
  if pat.size == 0 then
    return if lo ≤ lim then some lim else none
  if lim < lo + pat.size then
    return none
  let b0 := pat[0]!
  let mut k := lim - pat.size + 1
  while k > lo do
    k := k - 1
    if b[k]! == b0 && bytesEqAt b k pat then
      return some k
  return none

def sliceStr (b : ByteArray) (lo hi : Nat) : String :=
  String.fromUTF8! (b.extract lo hi)

def substrBytes (s : String) (lo hi : Nat) : String :=
  sliceStr s.toUTF8 lo hi

def findSubstr? (s pat : String) : Option Nat :=
  let sb := s.toUTF8
  findBytesIn sb 0 sb.size pat.toUTF8

def rfindSubstr? (s pat : String) : Option Nat :=
  let sb := s.toUTF8
  rfindBytesIn sb 0 sb.size pat.toUTF8

def containsSubstr (s pat : String) : Bool :=
  (findSubstr? s pat).isSome

def splitOnce? (s sep : String) : Option (String × String) := do
  let sb := s.toUTF8
  let sepb := sep.toUTF8
  let idx ← findBytesIn sb 0 sb.size sepb
  some (sliceStr sb 0 idx, sliceStr sb (idx + sepb.size) sb.size)

def rsplitOnce? (s sep : String) : Option (String × String) := do
  let sb := s.toUTF8
  let sepb := sep.toUTF8
  let idx ← rfindBytesIn sb 0 sb.size sepb
  some (sliceStr sb 0 idx, sliceStr sb (idx + sepb.size) sb.size)

def splitWhitespace (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for c in s.toList do
    if c.isWhitespace then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
    else
      cur := c :: cur
  if !cur.isEmpty then
    out := out.push (String.ofList cur.reverse)
  return out

/-- Matches Rust `str::lines()` exactly. -/
def rustLines (s : String) : Array String := Id.run do
  if s.isEmpty then
    return #[]
  let s1 := match stripSuffix? s "\n" with
    | some r => r
    | none => s
  let parts := s1.splitOn "\n"
  let mut out := Array.mkEmpty parts.length
  for p in parts do
    let clean := match stripSuffix? p "\r" with
      | some r => r
      | none => p
    out := out.push clean
  return out

def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def natToHexLower (n : Nat) : String :=
  if n == 0 then "0"
  else
    let rec go (fuel m : Nat) (acc : List Char) : List Char :=
      match fuel with
      | 0 => acc
      | fuel + 1 =>
        if m == 0 then acc
        else go fuel (m / 16) (hexDigitLower (m % 16) :: acc)
    String.ofList (go 32 n [])

/-- Formats a string like Rust `{s:?}` for error messages. -/
def rustDebugStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '\\' then out := out ++ "\\\\"
    else if c == '"' then out := out ++ "\\\""
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if c == '\t' then out := out ++ "\\t"
    else if c.toNat < 0x20 || c.toNat == 0x7F then
      out := out ++ "\\u{" ++ natToHexLower c.toNat ++ "}"
    else
      out := out.push c
  out := out.push '"'
  return out

-- ============================================================================
-- HTML Scanner Data Structures & Functions (`html_scan.rs`)
-- ============================================================================

structure HtmlStep where
  depth : Nat
  attrs : Option String
  text : String
  cont : Array String
  kids : Array HtmlStep
  deriving Repr, Inhabited

partial def HtmlStep.beq (a b : HtmlStep) : Bool :=
  a.depth == b.depth &&
  a.attrs == b.attrs &&
  a.text == b.text &&
  a.cont == b.cont &&
  a.kids.size == b.kids.size &&
  Id.run do
    for i in [0:a.kids.size] do
      if !HtmlStep.beq a.kids[i]! b.kids[i]! then
        return false
    return true

instance : BEq HtmlStep := ⟨HtmlStep.beq⟩

structure HtmlBlock where
  clause : String
  clauseK : Nat
  span : Nat × Nat
  line : Nat
  text : String
  deriving Repr, Inhabited

structure HtmlAlg where
  clause : String
  idx : Nat
  span : Nat × Nat
  line : Nat
  attrs : String
  text : String
  keySpan : Option (Nat × Nat)
  keyText : Option String
  base : Nat
  closeIndent : Nat
  steps : Array HtmlStep
  deriving Repr, Inhabited

structure HtmlEq where
  clause : String
  idx : Nat
  span : Nat × Nat
  line : Nat
  indent : Nat
  text : String
  lineText : String
  deriving Repr, Inhabited

inductive EarlyLayout where
  | inline
  | block
  | raw
  deriving Repr, BEq, DecidableEq, Inhabited

structure HtmlEarly where
  clause : String
  idx : Nat
  span : Nat × Nat
  line : Nat
  indent : Nat
  layout : EarlyLayout
  text : String
  bodyText : String
  keys : Array ((Nat × Nat) × String)
  deriving Repr, Inhabited

structure ClauseInfo where
  id : String
  start : Nat
  end_ : Nat
  h1 : String
  deriving Repr, Inhabited

structure SpliceItem where
  start : Nat
  end_ : Nat
  text : String
  label : String
  deriving Repr, Inhabited

structure HtmlSpec where
  src : String
  srcBytes : ByteArray
  clauses : Array ClauseInfo
  blocks : Array HtmlBlock
  algs : Array HtmlAlg
  algMap : Std.TreeMap (String × Nat) Nat
  eqs : Array HtmlEq
  eqMap : Std.TreeMap (String × Nat) Nat
  early : Array HtmlEarly
  earlyMap : Std.TreeMap (String × Nat) Nat
  exampleAlgs : Nat
  deriving Inhabited

def buildNlOffsets (b : ByteArray) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for i in [0:b.size] do
    if b[i]! == 0x0A then
      out := out.push i
  return out

def lineOfNl (nlOffsets : Array Nat) (pos : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := nlOffsets.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if nlOffsets[mid]! < pos then
      lo := mid + 1
    else
      hi := mid
  return lo + 1

def lineOf (s : String) (pos : Nat) : Nat := Id.run do
  let b := s.toUTF8
  let lim := Nat.min pos b.size
  let mut cnt := 0
  for i in [0:lim] do
    if b[i]! == 0x0A then
      cnt := cnt + 1
  return cnt + 1

def columnBytes (b : ByteArray) (pos : Nat) : Nat :=
  match rfindByteBefore b 0 pos 0x0A with
  | some n => pos - (n + 1)
  | none => pos

def column (s : String) (pos : Nat) : Nat :=
  columnBytes s.toUTF8 pos

def attr (tag name : String) : Option String := do
  let key := s!" {name}=\""
  let tb := tag.toUTF8
  let kb := key.toUTF8
  let pos ← findBytesIn tb 0 tb.size kb
  let i := pos + kb.size
  let j ← findByteFrom tb i tb.size '"'.toNat.toUInt8
  some (sliceStr tb i j)

def stepLine (ln : String) : Option (Nat × Option String × String) := do
  let t := trimStartStr ln
  let indent := ln.utf8ByteSize - t.utf8ByteSize
  let rest ← stripPrefix? t "1. "
  if let some r := stripPrefix? rest "[" then
    if let some e := findSubstr? r "]" then
      let rb := r.toUTF8
      let attrStr := sliceStr rb 0 e
      let after := sliceStr rb (e + 1) rb.size
      let text := (stripPrefix? after " ").getD after
      return (indent, some attrStr, text)
  return (indent, none, rest)

partial def pushStepAtPath (roots : Array HtmlStep) (path : List Nat) (st : HtmlStep) : Array HtmlStep × Nat :=
  match path with
  | [] => (roots.push st, roots.size)
  | idx :: rest =>
    let cur := roots[idx]!
    match rest with
    | [] =>
      let k := cur.kids.size
      let cur' := { cur with kids := cur.kids.push st }
      (roots.set! idx cur', k)
    | _ =>
      let (kids', k) := pushStepAtPath cur.kids rest st
      (roots.set! idx { cur with kids := kids' }, k)

partial def pushContAtPath (roots : Array HtmlStep) (path : List Nat) (ln : String) : Array HtmlStep :=
  match path with
  | [] => roots
  | idx :: rest =>
    let cur := roots[idx]!
    match rest with
    | [] => roots.set! idx { cur with cont := cur.cont.push ln }
    | _ => roots.set! idx { cur with kids := pushContAtPath cur.kids rest ln }

def stepTree (body : String) : Except String (Nat × Array HtmlStep × Nat) := Id.run do
  let lines := (body.splitOn "\n").toArray
  if lines.size < 2 || !lines[0]!.isEmpty then
    return .error "an emu-alg body that does not start on a new line"
  let last := lines[lines.size - 1]!
  if !last.toList.all (· == ' ') then
    return .error "text before </emu-alg> on its line"
  let closeIndent := last.utf8ByteSize
  let mut roots : Array HtmlStep := #[]
  let mut base : Option Nat := none
  let mut path : Array Nat := #[]

  for idx in [1 : lines.size - 1] do
    let ln := lines[idx]!
    match stepLine ln with
    | some (indent, attrs, text) =>
      if base.isNone then
        base := some indent
      let b := base.getD indent
      if indent < b || (indent - b) % 2 != 0 then
        return .error s!"irregular indentation: {rustDebugStr ln}"
      let depth := (indent - b) / 2
      if depth > path.size then
        return .error s!"a step nested too deep: {rustDebugStr ln}"
      path := path.extract 0 depth
      let st : HtmlStep := { depth, attrs, text, cont := #[], kids := #[] }
      if depth == 0 then
        let k := roots.size
        roots := roots.push st
        path := path.push k
      else
        let (roots', k) := pushStepAtPath roots path.toList st
        roots := roots'
        path := path.push k
    | none =>
      if path.isEmpty then
        return .error s!"text before the first step: {rustDebugStr ln}"
      roots := pushContAtPath roots path.toList ln

  return .ok (base.getD 0, roots, closeIndent)

partial def printStepTree (base closeIndent : Nat) (steps : Array HtmlStep) : String :=
  let rec go (ss : Array HtmlStep) (acc : Array String) : Array String := Id.run do
    let mut out := acc
    for s in ss do
      let pad := repeatSpaces (base + 2 * s.depth)
      let attrPart := match s.attrs with
        | some a => s!"[{a}] "
        | none => ""
      out := out.push s!"\n{pad}1. {attrPart}{s.text}"
      for c in s.cont do
        out := out.push s!"\n{c}"
      out := go s.kids out
    return out
  let parts := go steps #[]
  let joined := String.join parts.toList
  joined ++ "\n" ++ repeatSpaces closeIndent

def instanceAlgText (raw param name : String) : String := Id.run do
  let varTag := s!"<var>{param}</var>"
  let rb := raw.toUTF8
  let n := rb.size
  let codeOpen := "<code>".toUTF8
  let codeClose := "</code>".toUTF8
  let starQuoteOpen := "*\"".toUTF8
  let starQuoteClose := "\"*".toUTF8
  let mut out := ByteArray.emptyWithCapacity (n + 64)
  let mut i := 0
  while i < n do
    if bytesEqAt rb i codeOpen then
      let afterOpen := i + codeOpen.size
      if let some closePos := findBytesIn rb afterOpen n codeClose then
        let inner := (sliceStr rb afterOpen closePos).replace varTag name
        let ib := inner.toUTF8
        let q := ib.size ≥ 2 &&
          ib[0]! == '"'.toNat.toUInt8 &&
          ib[ib.size - 1]! == '"'.toNat.toUInt8 &&
          (findByteFrom ib 1 (ib.size - 1) '"'.toNat.toUInt8).isNone
        let repl := (if q then s!"*{inner}*" else s!"<code>{inner}</code>").toUTF8
        out := repl.copySlice 0 out out.size repl.size false
        i := closePos + codeClose.size
        continue
    if bytesEqAt rb i starQuoteOpen then
      let afterOpen := i + starQuoteOpen.size
      if let some closePos := findBytesIn rb afterOpen n starQuoteClose then
        let inner := (sliceStr rb afterOpen closePos).replace varTag name
        let repl := s!"*\"{inner}\"*".toUTF8
        out := repl.copySlice 0 out out.size repl.size false
        i := closePos + starQuoteClose.size
        continue
    out := rb.copySlice i out out.size 1 false
    i := i + 1
  return String.fromUTF8! out

def earliestBytes (b : ByteArray) (fromPos endBound : Nat) (pats : Array ByteArray) : Option (Nat × Nat) := Id.run do
  -- Search within `fromPos .. endBound` first (fast bounded scan).
  let mut best : Option (Nat × Nat) := none
  for k in [0:pats.size] do
    if let some pos := findBytesIn b fromPos (Nat.min b.size (endBound + 16)) pats[k]! then
      match best with
      | none => best := some (pos, k)
      | some (bp, _) => if pos < bp then best := some (pos, k)
  if best.isSome then
    return best
  -- Fallback to full scan past endBound only to distinguish EOF (`none`) vs match `>= endBound`.
  for k in [0:pats.size] do
    if let some pos := findBytesIn b fromPos b.size pats[k]! then
      match best with
      | none => best := some (pos, k)
      | some (bp, _) => if pos < bp then best := some (pos, k)
  return best

def HtmlSpec.scan (src : String) : Except String HtmlSpec := Id.run do
  let b := src.toUTF8
  let n := b.size
  let nlOffsets := buildNlOffsets b

  let tagEmuClause := "<emu-clause".toUTF8
  let tagEmuAnnex := "<emu-annex".toUTF8
  let closeEmuClause := "</emu-clause>".toUTF8
  let closeEmuAnnex := "</emu-annex>".toUTF8
  let tagEmuGrammar := "<emu-grammar".toUTF8
  let closeEmuGrammar := "</emu-grammar>".toUTF8
  let tagEmuAlg := "<emu-alg".toUTF8
  let closeEmuAlg := "</emu-alg>".toUTF8
  let tagH1Open := "<h1>".toUTF8
  let tagH1Close := "</h1>".toUTF8

  let mut clauses : Array ClauseInfo := #[]
  let mut stack : Array (Option Nat) := #[]
  let mut blockCounts : Std.TreeMap String Nat := {}
  let mut blocks : Array HtmlBlock := #[]
  let mut algs : Array HtmlAlg := #[]
  let mut algCounts : Std.TreeMap Nat Nat := {}
  let mut lastAlgEnd : Std.TreeMap Nat Nat := {}
  let mut exampleAlgs : Nat := 0

  let isOpenTag := fun (p : Nat) (t : ByteArray) =>
    bytesEqAt b p t && p + t.size < n &&
      (let c := b[p + t.size]!; c == '>'.toNat.toUInt8 || c == ' '.toNat.toUInt8)

  let mut i := 0
  while i < n do
    let some p := findByteFrom b i n '<'.toNat.toUInt8 | break
    if isOpenTag p tagEmuClause || isOpenTag p tagEmuAnnex then
      let some gtPos := findByteFrom b p n '>'.toNat.toUInt8
        | return .error "unclosed emu-clause/annex"
      let endPos := gtPos + 1
      let tag := sliceStr b p endPos
      match attr tag "id" with
      | some id =>
        let ci := clauses.size
        clauses := clauses.push { id, start := endPos, end_ := 0, h1 := "" }
        stack := stack.push (some ci)
      | none =>
        stack := stack.push none
      i := endPos
    else if bytesEqAt b p closeEmuClause || bytesEqAt b p closeEmuAnnex then
      if stack.isEmpty then
        return .error s!"spec.html:{lineOfNl nlOffsets p}: unbalanced clause close"
      let c := stack[stack.size - 1]!
      stack := stack.pop
      if let some ci := c then
        clauses := clauses.modify ci fun cl => { cl with end_ := p }
      i := p + 1
    else if isOpenTag p tagEmuGrammar then
      let some gtPos := findByteFrom b p n '>'.toNat.toUInt8
        | return .error "unclosed emu-grammar"
      let gt := gtPos + 1
      let some close := findBytesIn b gt n closeEmuGrammar
        | return .error "unclosed emu-grammar"
      let attrs := trimStr (sliceStr b (p + tagEmuGrammar.size) (gt - 1))
      let isDef := containsSubstr attrs "type=\"definition\"" &&
        !(splitWhitespace attrs).any (· == "example")
      if isDef then
        let some ci := stack.findSomeRev? id
          | return .error s!"spec.html:{lineOfNl nlOffsets p}: definition grammar outside clause"
        let cid := clauses[ci]!.id
        let k := blockCounts.getD cid 0
        blockCounts := blockCounts.insert cid (k + 1)
        blocks := blocks.push {
          clause := cid
          clauseK := k
          span := (gt, close)
          line := lineOfNl nlOffsets p
          text := sliceStr b gt close
        }
      i := close + closeEmuGrammar.size
    else if isOpenTag p tagEmuAlg then
      let some gtPos := findByteFrom b p n '>'.toNat.toUInt8
        | return .error "unclosed emu-alg"
      let gt := gtPos + 1
      let some close := findBytesIn b gt n closeEmuAlg
        | return .error "unclosed emu-alg"
      let endTag := close + closeEmuAlg.size
      let some ci := stack.findSomeRev? id
        | return .error s!"spec.html:{lineOfNl nlOffsets p}: emu-alg outside clause"
      let attrs := trimStr (sliceStr b (p + tagEmuAlg.size) (gt - 1))
      let idx := algCounts.getD ci 0
      algCounts := algCounts.insert ci (idx + 1)
      let lo := lastAlgEnd.getD ci clauses[ci]!.start
      lastAlgEnd := lastAlgEnd.insert ci endTag
      if (splitWhitespace attrs).any (· == "example") then
        exampleAlgs := exampleAlgs + 1
      else
        let raw := sliceStr b gt close
        let (base, steps, closeIndent) ← match stepTree raw with
          | .ok res => pure res
          | .error e => return .error s!"spec.html:{lineOfNl nlOffsets p}: {e}"
        let (keySpan, keyText) :=
          match rfindBytesIn b lo p tagEmuGrammar with
          | some absG =>
            let a := (findByteFrom b absG n '>'.toNat.toUInt8).get! + 1
            let bPos := (findBytesIn b a n closeEmuGrammar).get!
            (some (a, bPos), some (sliceStr b a bPos))
          | none => (none, none)
        algs := algs.push {
          clause := clauses[ci]!.id
          idx
          span := (gt, close)
          line := lineOfNl nlOffsets p
          attrs
          text := raw
          keySpan
          keyText
          base
          closeIndent
          steps
        }
      i := endTag
    else
      i := p + 1

  if !stack.isEmpty then
    return .error "unclosed clause at end of spec.html"

  for ci in [0:clauses.size] do
    let c := clauses[ci]!
    let mut k := c.start
    while k < c.end_ && isAsciiWsByte b[k]! do
      k := k + 1
    if k + tagH1Open.size ≤ c.end_ && bytesEqAt b k tagH1Open then
      if let some ePos := findBytesIn b (k + tagH1Open.size) c.end_ tagH1Close then
        clauses := clauses.set! ci { c with h1 := sliceStr b (k + tagH1Open.size) ePos }

  -- Equation bullets: `<li>\n  The <SDO> of <emu-grammar>...</emu-grammar> is ...\n</li>`
  let tagLiOpen := "<li>".toUTF8
  let tagLiClose := "</li>".toUTF8
  let patThe := "The ".toUTF8
  let mut eqs : Array HtmlEq := #[]
  let mut scanPos := 0
  while scanPos < n do
    let some liPos := findBytesIn b scanPos n tagLiOpen | break
    let bodyStart := liPos + 4
    let some bodyEnd := findBytesIn b bodyStart n tagLiClose
      | scanPos := bodyStart; continue
    scanPos := bodyEnd + 5
    let mut tPos := bodyStart
    while tPos < bodyEnd && isAsciiWsByte b[tPos]! do
      tPos := tPos + 1
    if !bytesEqAt b tPos patThe then
      continue
    let raw := sliceStr b bodyStart bodyEnd
    let t := trimStartStr raw
    let some afterThe := stripPrefix? t "The " | continue
    let some sp := findSubstr? afterThe " " | continue
    let sdoName := substrBytes afterThe 0 sp
    if sp == 0 || !sdoName.toList.all isAsciiAlnum then
      continue
    let afterSdo := substrBytes afterThe sp afterThe.utf8ByteSize
    if !afterSdo.startsWith " of <emu-grammar" then
      continue
    let indent := columnBytes b liPos
    let lead := "\n" ++ repeatSpaces (indent + 2)
    let trail := "\n" ++ repeatSpaces indent
    let lineTextOpt := (stripPrefix? raw lead).bind (stripSuffix? · trail) |>.filter (!containsSubstr · "\n")
    let some lineText := lineTextOpt
      | return .error s!"spec.html:{lineOfNl nlOffsets liPos}: equation bullet not formatted on one line"
    let mut bestCi : Option Nat := none
    for ci in [0:clauses.size] do
      let c := clauses[ci]!
      if c.start ≤ liPos && liPos < c.end_ then
        match bestCi with
        | none => bestCi := some ci
        | some prev => if clauses[prev]!.start ≤ c.start then bestCi := some ci
    let some ci := bestCi
      | return .error s!"spec.html:{lineOfNl nlOffsets liPos}: equation outside clause"
    let idx := algCounts.getD ci 0
    algCounts := algCounts.insert ci (idx + 1)
    eqs := eqs.push {
      clause := clauses[ci]!.id
      idx
      span := (bodyStart, bodyEnd)
      line := lineOfNl nlOffsets liPos
      indent
      text := raw
      lineText
    }

  -- Early error rules inside `<h1>Static Semantics: Early Errors</h1>` clauses
  let earlyH1Bytes := "<h1>Static Semantics: Early Errors</h1>".toUTF8
  let tagEmuGrammarFull := "<emu-grammar>".toUTF8
  let earlyStopTags := #[tagEmuClause, tagEmuAnnex, closeEmuClause, closeEmuAnnex]
  let ulPats := #[tagLiOpen, tagLiClose, "<ul".toUTF8, "</ul>".toUTF8]
  let mut early : Array HtmlEarly := #[]

  for ci in [0:clauses.size] do
    let c := clauses[ci]!
    if c.h1 != "Static Semantics: Early Errors" then
      continue
    let some absH1 := findBytesIn b c.start c.end_ earlyH1Bytes | continue
    let lineStart := match rfindByteBefore b 0 absH1 0x0A with
      | some k => k + 1
      | none => 0
    let col := absH1 - lineStart
    let maxEnd := c.end_ + closeEmuClause.size
    let searchLim := Nat.min n maxEnd
    let mut minTagPos : Option Nat := none
    for stTag in earlyStopTags do
      if let some pos := findBytesIn b absH1 searchLim stTag then
        match minTagPos with
        | none => minTagPos := some pos
        | some mp => if pos < mp then minTagPos := some pos
    let endBound := Nat.min (minTagPos.getD c.end_) maxEnd
    let mut idx := algCounts.getD ci 0
    let mut last := absH1 + earlyH1Bytes.size
    let ulNeedle := (repeatSpaces col ++ "<ul>").toUTF8
    let mut cur := last
    while cur < endBound do
      let ls := cur
      let nl := (findByteFrom b ls endBound 0x0A).getD endBound
      cur := if nl < endBound then nl + 1 else endBound
      if !(ls + ulNeedle.size ≤ nl && bytesEqAt b ls ulNeedle) then
        continue
      let atPos := ls + ulNeedle.size
      let mut keys : Array ((Nat × Nat) × String) := #[]
      let mut gpos := last
      while gpos < atPos do
        let some gStart := findBytesIn b gpos atPos tagEmuGrammarFull | break
        let a := gStart + tagEmuGrammarFull.size
        let some bPos := findBytesIn b a atPos closeEmuGrammar | break
        keys := keys.push ((a, bPos), sliceStr b a bPos)
        gpos := bPos + closeEmuGrammar.size
      let mut depth := 0
      let mut liOpen : Option (Nat × Nat) := none
      let mut q := atPos
      let mut doneUl := false
      while !doneUl do
        let some (o, k) := earliestBytes b q endBound ulPats
          | return .error s!"spec.html:{lineOfNl nlOffsets ls}: unclosed <ul> in Early Errors"
        if o ≥ endBound then
          doneUl := true
        else if k == 0 && depth == 0 then
          liOpen := some (columnBytes b o, o + 4)
          q := o + 4
        else if k == 1 && depth == 0 then
          let some (indent, a) := liOpen
            | return .error "stray </li> in Early Errors"
          liOpen := none
          let raw := sliceStr b a o
          let lead := "\n" ++ repeatSpaces (indent + 2)
          let trail := "\n" ++ repeatSpaces indent
          let (layout, bodyText) :=
            if !containsSubstr raw "\n" then
              (EarlyLayout.inline, raw)
            else
              match (stripPrefix? raw lead).bind (stripSuffix? · trail) with
              | some inner =>
                if !containsSubstr inner "\n" then (EarlyLayout.block, inner)
                else (EarlyLayout.raw, raw)
              | none => (EarlyLayout.raw, raw)
          early := early.push {
            clause := c.id
            idx
            span := (a, o)
            line := lineOfNl nlOffsets a
            indent
            layout
            text := raw
            bodyText
            keys
          }
          idx := idx + 1
          q := o + 5
        else if k == 2 then
          depth := depth + 1
          q := o + 3
        else if k == 3 && depth == 0 then
          last := o + 5
          cur := last
          doneUl := true
        else if k == 3 then
          depth := depth - 1
          q := o + 5
        else
          q := o + 1
    algCounts := algCounts.insert ci idx

  let mut algMap : Std.TreeMap (String × Nat) Nat := {}
  for k in [0:algs.size] do
    let a := algs[k]!
    algMap := algMap.insert (a.clause, a.idx) k
  let mut eqMap : Std.TreeMap (String × Nat) Nat := {}
  for k in [0:eqs.size] do
    let eq := eqs[k]!
    eqMap := eqMap.insert (eq.clause, eq.idx) k
  let mut earlyMap : Std.TreeMap (String × Nat) Nat := {}
  for k in [0:early.size] do
    let e := early[k]!
    earlyMap := earlyMap.insert (e.clause, e.idx) k

  return .ok {
    src
    srcBytes := b
    clauses
    blocks
    algs
    algMap
    eqs
    eqMap
    early
    earlyMap
    exampleAlgs
  }

def findH1TemplateParam (h1 : String) : Option String := Id.run do
  let hb := h1.toUTF8
  let n := hb.size
  let mut pos := 0
  while pos < n do
    let some i := findByteFrom hb pos n '_'.toNat.toUInt8 | break
    let after := i + 1
    let some j := findByteFrom hb after n '_'.toNat.toUInt8 | break
    let w := sliceStr hb after j
    if !w.isEmpty && w.toList.all (fun ch => isAsciiAlnum ch || ch == '_') then
      return some w
    pos := j + 1
  return none

def HtmlSpec.instance_ (self : HtmlSpec) (cid : String) (idx : Nat) : Option String := do
  let (tmpl, name) ← splitOnce? cid "/"
  let dfnPat := s!"<dfn>%{name}%</dfn>".toUTF8
  if (findBytesIn self.srcBytes 0 self.srcBytes.size dfnPat).isNone then
    none
  let c ← self.clauses.find? (·.id == tmpl)
  let param ← findH1TemplateParam c.h1
  let ai ← self.algMap.get? (tmpl, idx)
  some (instanceAlgText self.algs[ai]!.text param name)

def HtmlSpec.blockByClauseK (self : HtmlSpec) (clause : String) (k : Nat) : Option HtmlBlock :=
  self.blocks.find? (fun b => b.clause == clause && b.clauseK == k)

def HtmlSpec.splice (self : HtmlSpec) (items : Array SpliceItem) : Except String String := Id.run do
  let sorted := items.qsort fun a b =>
    if a.start != b.start then a.start < b.start
    else b.end_ < a.end_
  let mut dedup : Array SpliceItem := Array.mkEmpty sorted.size
  for it in sorted do
    if !dedup.isEmpty then
      let prev := dedup[dedup.size - 1]!
      if prev.start == it.start && prev.end_ == it.end_ then
        if prev.text != it.text then
          return .error s!"conflicting splice replacements at {it.start}..{it.end_} ({prev.label} vs {it.label})"
        continue
      if it.start < prev.end_ then
        if it.end_ ≤ prev.end_ then
          let offA := it.start - prev.start
          let offB := it.end_ - prev.start
          let pb := prev.text.toUTF8
          let sliceMatch :=
            offB ≤ pb.size && String.fromUTF8? (pb.extract offA offB) == some it.text
          if !sliceMatch then
            return .error s!"nested splice mismatch: {it.label} ({it.start}..{it.end_}) inside {prev.label} ({prev.start}..{prev.end_})"
          continue
        return .error s!"overlapping splice spans: {prev.label} ({prev.start}..{prev.end_}) and {it.label} ({it.start}..{it.end_})"
    dedup := dedup.push it

  let sb := self.srcBytes
  let mut out := ByteArray.emptyWithCapacity (sb.size + 1024)
  let mut pos := 0
  for it in dedup do
    out := sb.copySlice pos out out.size (it.start - pos) false
    let tb := it.text.toUTF8
    out := tb.copySlice 0 out out.size tb.size false
    pos := it.end_
  out := sb.copySlice pos out out.size (sb.size - pos) false
  return .ok (String.fromUTF8! out)

end Tools.SpecTecHtml
