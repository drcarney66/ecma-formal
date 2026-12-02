module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.Parse
public import Tools.SpecTec.Print
public import Tools.SpecTecHtml.HtmlScan
public import Tools.SpecTecHtml.Meta
public import Std.Data.TreeMap
public import Std.Data.TreeSet

@[expose] public section

namespace Tools.SpecTecHtml

open Tools.SpecTec
open Tools.SpecTec.Parse (parseStr)
open Tools.SpecTec.Print (printRule)

def codePoints : Array String :=
  #["TAB", "VT", "FF", "ZWNBSP", "USP", "LF", "CR", "LS", "PS"]

def grammarPhrases : Array (String × String) := #[
  ("any Unicode code point", "anyCodePoint"),
  ("any Unicode code point with the Unicode property \u201cID_Start\u201d", "idStart"),
  ("any Unicode code point with the Unicode property \u201cID_Continue\u201d", "idContinue"),
  ("any Unicode code point in the inclusive interval from U+D800 to U+DBFF", "leadSurrogate"),
  ("any Unicode code point in the inclusive interval from U+DC00 to U+DFFF", "trailSurrogate")
]

def grammarConditions : Array (String × String) := #[
  ("the MV of |HexDigits| > 0x10FFFF", "mvAbove10FFFF"),
  ("the MV of |HexDigits| \u2264 0x10FFFF", "mvAtMost10FFFF"),
  ("the MV of |Hex4Digits| is in the inclusive interval from 0xD800 to 0xDBFF", "mvLead"),
  ("the MV of |Hex4Digits| is in the inclusive interval from 0xDC00 to 0xDFFF", "mvTrail"),
  ("the MV of |Hex4Digits| is not in the inclusive interval from 0xD800 to 0xDFFF", "mvNonSurrogate"),
  ("the CapturingGroupNumber of |DecimalEscape| is \u2264 CountLeftCapturingParensWithin(the |Pattern| containing |DecimalEscape|)", "groupNumberAtMostCount")
]

def grammarEntities : Array (String × String) := #[
  ("&lt;", "<"),
  ("&gt;", ">"),
  ("&amp;", "&"),
  ("&grave;", "`"),
  ("&notin;", "\u2209"),
  ("&isin;", "\u2208"),
  ("&le;", "\u2264"),
  ("&ldquo;", "\u201c"),
  ("&rdquo;", "\u201d")
]

def hexDigitUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('A'.toNat + (n - 10))

def hexUpperPad4 (n : Nat) : String :=
  let digits : List Char :=
    if n == 0 then ['0']
    else
      let rec go (fuel m : Nat) (acc : List Char) : List Char :=
        match fuel with
        | 0 => acc
        | fuel + 1 =>
          if m == 0 then acc
          else go fuel (m / 16) (hexDigitUpper (m % 16) :: acc)
      go 16 n []
  let pad := if digits.length < 4 then List.replicate (4 - digits.length) '0' else []
  String.ofList (pad ++ digits)

def spellChar (c : Char) : String :=
  let cs := String.singleton c
  match grammarEntities.find? (fun (_, d) => d == cs) with
  | some (e, _) => e
  | none =>
    if !isAsciiChar c || isAsciiControl c then
      s!"&#x{hexUpperPad4 c.toNat};"
    else
      cs

def spellChars (keepGt : Bool) (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if keepGt && c == '>' then
      out := out.push '>'
    else
      out := out ++ spellChar c
  return out

def renderTerminal (t : Terminal) : String :=
  match t with
  | .text text alt =>
    if text == "`" then
      if alt then "`&grave;`" else "```"
    else
      s!"`{spellChars alt text}`"
  | .cp name => s!"&lt;{name}&gt;"

def signStr (s : ParamSign) : String :=
  match s with
  | .plus => "+"
  | .tilde => "~"
  | .quest => "?"

def renderSym (s : GrammarSym) : String :=
  match s with
  | .t t => renderTerminal t
  | .nt n args =>
    if args.isEmpty then n
    else
      let xs := args.map fun a => s!"{signStr a.sign}{a.param}"
      s!"{n}[{", ".intercalate xs}]"

def renderLookItem (i : LookItem) : String :=
  match i with
  | .t t => renderTerminal t
  | .noLT => "[no LineTerminator here]"

def renderLookSeq (xs : List LookItem) : String :=
  " ".intercalate (xs.map renderLookItem)

def renderLookSet (ss : List (List LookItem)) : String :=
  let inner := ss.map renderLookSeq
  "{ " ++ ", ".intercalate inner ++ " }"

def renderLookahead (l : Lookahead) : String :=
  match l with
  | .eq s => s!"[lookahead == {renderLookSeq s}]"
  | .ne s => s!"[lookahead != {renderLookSeq s}]"
  | .mem ss => s!"[lookahead &isin; {renderLookSet ss}]"
  | .notMem ss => s!"[lookahead &notin; {renderLookSet ss}]"
  | .notMemNt n => s!"[lookahead &notin; {n}]"

def phraseText (key : String) : Except String String :=
  match grammarPhrases.find? (fun (_, k) => k == key) with
  | some (t, _) => .ok t
  | none =>
    match grammarConditions.find? (fun (_, k) => k == key) with
    | some (t, _) => .ok t
    | none => .error s!"unknown grammar phrase key `{key}`"

def renderItem (i : GrammarItem) : Except String String := do
  match i with
  | .sym s opt => return renderSym s ++ (if opt then "?" else "")
  | .lookahead l => return renderLookahead l
  | .noLT => return "[no LineTerminator here]"
  | .empty => return "[empty]"
  | .butNot b (.sym ex) => return s!"{renderSym b} but not {renderSym ex}"
  | .butNot b (.oneOf syms orSep) =>
    let sep := if orSep then " or " else " "
    let xs := syms.map renderSym
    return s!"{renderSym b} but not one of {sep.intercalate xs}"
  | .onlyIf c =>
    let pt ← phraseText c
    return s!"[> but only if {spellChars true pt}]"
  | .phrase p =>
    let pt ← phraseText p
    return s!"&gt; {spellChars false pt}"

def renderRuleLines (r : Rule) : Except String (Array String) := do
  let params := if r.params.isEmpty then "" else "[" ++ ", ".intercalate r.params ++ "]"
  let col := match r.colons with
    | .one => ":"
    | .two => "::"
    | .three => ":::"
  let oneOf := match r.body with
    | .oneOf _ => " one of"
    | .alts _ => ""
  let mut lines : Array String := #[s!"{r.lhs}{params} {col}{oneOf}"]
  match r.body with
  | .alts alts =>
    for a in alts do
      let mut ln := "  "
      if !a.guard.isEmpty then
        let gs := a.guard.map fun g => (if g.plus then "+" else "~") ++ g.param
        ln := ln ++ "[" ++ ", ".intercalate gs ++ "] "
      let mut rhsParts : Array String := #[]
      for item in a.rhs do
        let itStr ← renderItem item
        rhsParts := rhsParts.push itStr
      ln := ln ++ " ".intercalate rhsParts.toList
      if let some l := a.label then
        ln := ln ++ " #" ++ l
      lines := lines.push ln
  | .oneOf rows =>
    for row in rows do
      let ts := row.map renderTerminal
      lines := lines.push ("  " ++ " ".intercalate ts)
  return lines

def renderRuleExact (r : Rule) : Except String String := do
  let ls ← renderRuleLines r
  return "\n".intercalate ls.toList

def formatBlock (indent : Nat) (fmtIgnore : Array Nat) (ruleTexts : Array String) : Except String String := do
  if indent < 2 then
    throw s!"grammar block indent {indent} < 2"
  let ind := repeatSpaces indent
  let mut parts : Array String := Array.mkEmpty ruleTexts.size
  for k in [0:ruleTexts.size] do
    let rtxt := ruleTexts[k]!
    let mut chunks : Array String := #[]
    if fmtIgnore.contains k then
      chunks := chunks.push s!"{ind}// emu-format ignore\n"
    for ln in rtxt.splitOn "\n" do
      chunks := chunks.push s!"{ind}{ln}\n"
    parts := parts.push (String.join chunks.toList)
  return "\n" ++ "\n".intercalate parts.toList ++ repeatSpaces (indent - 2)

-- ============================================================================
-- Grammarkdown Parser
-- ============================================================================

def decodeEntities (s : String) : Except String String := Id.run do
  let sb := s.toUTF8
  let n := sb.size
  let hexOpen := "&#x".toUTF8
  let mut out := ""
  let mut pos := 0
  while pos < n do
    let some ampPos := findByteFrom sb pos n '&'.toNat.toUInt8
      | out := out ++ sliceStr sb pos n; break
    out := out ++ sliceStr sb pos ampPos
    if bytesEqAt sb ampPos hexOpen then
      let hStart := ampPos + 3
      let some semiPos := findByteFrom sb hStart n ';'.toNat.toUInt8
        | return .error s!"unclosed character ref at {sliceStr sb ampPos n}"
      let hex := sliceStr sb hStart semiPos
      let fullRef := sliceStr sb ampPos (semiPos + 1)
      let some code := parseHexNat? hex
        | return .error s!"unknown character ref at {fullRef}"
      if !isValidUnicodeScalar code then
        return .error s!"unknown character ref at {fullRef}"
      let c := Char.ofNat code
      if !((!isAsciiChar c || isAsciiControl c) && spellChar c == fullRef) then
        return .error s!"unknown character ref at {fullRef}"
      out := out.push c
      pos := semiPos + 1
    else
      let mut matched : Option (String × String) := none
      for (e, d) in grammarEntities do
        if bytesEqAt sb ampPos e.toUTF8 then
          matched := some (e, d)
          break
      let some (e, d) := matched
        | return .error s!"unknown entity at {sliceStr sb ampPos n}"
      out := out ++ d
      pos := ampPos + e.utf8ByteSize
  return .ok out

def isGIdent (c : Char) : Bool :=
  isAsciiAlnum c || c == '_'

def isGIdentByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) || b == 0x5F

structure GramCur where
  s : String
  sb : ByteArray
  i : Nat

def GramCur.ofStr (s : String) : GramCur :=
  { s, sb := s.toUTF8, i := 0 }

abbrev GramM := StateT GramCur (Except String)

def curRest : GramM String := do
  let c ← get
  return sliceStr c.sb c.i c.sb.size

def curAt (p : String) : GramM Bool := do
  let c ← get
  return bytesEqAt c.sb c.i p.toUTF8

def curEat (p : String) : GramM Bool := do
  let c ← get
  let pb := p.toUTF8
  if bytesEqAt c.sb c.i pb then
    set { c with i := c.i + pb.size }
    return true
  else
    return false

def curEnd : GramM Bool := do
  let c ← get
  return c.i ≥ c.sb.size

def curIdent : GramM (Option String) := do
  let c ← get
  let mut k := c.i
  while k < c.sb.size && isGIdentByte c.sb[k]! do
    k := k + 1
  if k == c.i then
    return none
  let id := sliceStr c.sb c.i k
  set { c with i := k }
  return some id

def curErr (what : String) : GramM α := do
  let c ← get
  let r := sliceStr c.sb c.i c.sb.size
  throw s!"{what} at `{r}` in `{c.s}`"

def curExpect (p : String) : GramM Unit := do
  if !(← curEat p) then
    curErr s!"expected `{p}`"

def curTerminal : GramM (Option Terminal) := do
  if ← curEat "```" then
    return some (.text "`" false)
  if ← curEat "`" then
    let c ← get
    let some qPos := findByteFrom c.sb c.i c.sb.size '`'.toNat.toUInt8
      | throw s!"unclosed terminal in `{c.s}`"
    let raw := sliceStr c.sb c.i qPos
    if raw.isEmpty then
      curErr "empty terminal"
    let text ← liftExcept (decodeEntities raw)
    let alt := if text == "`" then raw == "&grave;" else containsSubstr raw ">"
    let t := Terminal.text text alt
    if renderTerminal t != s!"`{raw}`" then
      curErr s!"unknown terminal spelling `{raw}` for `{text}`"
    set { c with i := qPos + 1 }
    return some t
  if ← curEat "&lt;" then
    let c ← get
    let some gtPos := findBytesIn c.sb c.i c.sb.size "&gt;".toUTF8
      | throw s!"unclosed code point name in `{c.s}`"
    let name := sliceStr c.sb c.i gtPos
    if !codePoints.contains name then
      curErr s!"unknown code point <{name}>"
    set { c with i := gtPos + 4 }
    return some (.cp name)
  return none

def curSym : GramM (Option GrammarSym) := do
  if let some t ← curTerminal then
    return some (.t t)
  let c ← get
  if c.i ≥ c.sb.size || !isAsciiAlpha (Char.ofNat c.sb[c.i]!.toNat) then
    return none
  let some name ← curIdent | return none
  let mut args : Array NtArg := #[]
  if ← curEat "[" then
    while true do
      let c1 ← get
      let sign ←
        if c1.i < c1.sb.size && c1.sb[c1.i]! == '+'.toNat.toUInt8 then pure ParamSign.plus
        else if c1.i < c1.sb.size && c1.sb[c1.i]! == '~'.toNat.toUInt8 then pure ParamSign.tilde
        else if c1.i < c1.sb.size && c1.sb[c1.i]! == '?'.toNat.toUInt8 then pure ParamSign.quest
        else curErr "expected `+P`, `~P`, or `?P`"
      set { c1 with i := c1.i + 1 }
      let some param ← curIdent
        | throw s!"expected param in `{(← get).s}`"
      args := args.push { param, sign }
      if ← curEat "]" then
        break
      curExpect ", "
  return some (.nt name args.toList)

def curLookSeq : GramM (List LookItem) := do
  let mut seq : Array LookItem := #[]
  while true do
    if ← curEat "[no LineTerminator here]" then
      seq := seq.push .noLT
    else if let some t ← curTerminal then
      seq := seq.push (.t t)
    else
      break
    let hasMore := (← curAt " `") || (← curAt " [no LineTerminator here]") || (← curAt " &lt;")
    if !hasMore then
      break
    modify fun c => { c with i := c.i + 1 }
  if seq.isEmpty then
    curErr "empty lookahead sequence"
  return seq.toList

def curLookSet : GramM (List (List LookItem)) := do
  curExpect "{ "
  let first ← curLookSeq
  let mut set : Array (List LookItem) := #[first]
  while ← curEat ", " do
    let s ← curLookSeq
    set := set.push s
  curExpect " }"
  return set.toList

def curLookahead : GramM Lookahead := do
  let l ←
    if ← curEat "== " then
      pure (.eq (← curLookSeq))
    else if ← curEat "!= " then
      pure (.ne (← curLookSeq))
    else if ← curEat "&isin; " then
      pure (.mem (← curLookSet))
    else if ← curEat "&notin; " then
      if ← curAt "{" then
        pure (.notMem (← curLookSet))
      else
        let some nt ← curIdent
          | throw s!"expected NT in `{(← get).s}`"
        pure (.notMemNt nt)
    else
      curErr "unknown lookahead form"
  curExpect "]"
  return l

def curExclusion : GramM Exclusion := do
  if ← curEat "one of " then
    let some first ← curSym
      | throw s!"expected symbol after `one of` in `{(← get).s}`"
    let mut syms : Array GrammarSym := #[first]
    let mut orSep : Option Bool := none
    while !(← curEnd) do
      let o ←
        if ← curEat " or " then pure true
        else if ← curEat " " then pure false
        else curErr "expected `or` or space in exclusion"
      if let some prev := orSep then
        if prev != o then
          curErr "mixed `or` and space in exclusion"
      orSep := some o
      let some sym ← curSym
        | throw s!"expected excluded symbol in `{(← get).s}`"
      syms := syms.push sym
    return .oneOf syms.toList (orSep.getD true)
  else
    let some s ← curSym
      | throw s!"expected excluded symbol in `{(← get).s}`"
    return .sym s

def findPhraseKey (table : Array (String × String)) (text : String) : Except String String :=
  match table.find? (fun (t, _) => t == text) with
  | some (_, k) => .ok k
  | none => .error s!"unknown grammar phrase `{text}`"

def parseAlt (line : String) : Except String Alt := do
  let (label, textEnd) :=
    match rfindSubstr? line " #" with
    | some k =>
      let l := substrBytes line (k + 2) line.utf8ByteSize
      if !l.isEmpty && l.toList.all isGIdent then (some l, k)
      else (none, line.utf8ByteSize)
    | none => (none, line.utf8ByteSize)
  let body := substrBytes line 0 textEnd
  let action : GramM Alt := do
    if ← curEat "&gt; " then
      let decoded ← liftExcept (decodeEntities (← curRest))
      let p ← liftExcept (findPhraseKey grammarPhrases decoded)
      return { guard := [], rhs := [.phrase p], label }
    let mut guard : Array ParamArg := #[]
    if (← curAt "[+") || (← curAt "[~") then
      modify fun c => { c with i := c.i + 1 }
      while true do
        let plus ← curEat "+"
        if !plus then
          if !(← curEat "~") then
            curErr "expected `+P` or `~P`"
        let some param ← curIdent
          | throw s!"expected guard param in `{line}`"
        guard := guard.push { param, plus }
        if ← curEat "] " then
          break
        curExpect ", "
    let mut rhs : Array GrammarItem := #[]
    while !(← curEnd) do
      if !rhs.isEmpty then
        curExpect " "
      if ← curEat "[empty]" then
        rhs := rhs.push .empty
      else if ← curEat "[no LineTerminator here]" then
        rhs := rhs.push .noLT
      else if ← curEat "[lookahead " then
        rhs := rhs.push (.lookahead (← curLookahead))
      else if (← curEat "[> but only if ") || (← curEat "[&gt; but only if ") then
        let c ← get
        let some brPos := findByteFrom c.sb c.i c.sb.size ']'.toNat.toUInt8
          | throw s!"unclosed onlyIf in `{line}`"
        let condRaw := sliceStr c.sb c.i brPos
        let decoded ← liftExcept (decodeEntities condRaw)
        let cond ← liftExcept (findPhraseKey grammarConditions decoded)
        set { c with i := brPos + 1 }
        rhs := rhs.push (.onlyIf cond)
      else if let some s ← curSym then
        if ← curEat " but not " then
          rhs := rhs.push (.butNot s (← curExclusion))
        else
          let opt ← curEat "?"
          rhs := rhs.push (.sym s opt)
      else
        curErr "unknown grammar item"
    if rhs.isEmpty then
      curErr "empty alternative RHS"
    return { guard := guard.toList, rhs := rhs.toList, label }
  let (alt, _) ← action.run (GramCur.ofStr body)
  return alt

def parseHeading (line : String) : Except String (String × List String × Colons × Bool) := do
  let action : GramM (String × List String × Colons × Bool) := do
    let some name ← curIdent
      | throw s!"expected LHS heading in `{line}`"
    let mut params : Array String := #[]
    if ← curEat "[" then
      while true do
        let some p ← curIdent
          | throw s!"expected param in `{line}`"
        params := params.push p
        if ← curEat "]" then
          break
        curExpect ", "
    let colons ←
      if ← curEat " :::" then pure Colons.three
      else if ← curEat " ::" then pure Colons.two
      else if ← curEat " :" then pure Colons.one
      else curErr "expected `:`, `::`, or `:::`"
    let oneOf ← curEat " one of"
    if !(← curEnd) then
      curErr "trailing text after rule heading"
    return (name, params.toList, colons, oneOf)
  let (res, _) ← action.run (GramCur.ofStr line)
  return res

structure ParsedHtmlBlock where
  indent : Nat
  fmtIgnore : Array Nat
  rules : Array (Rule × String)
  deriving Repr, Inhabited

def parseHtmlBlock (b : HtmlBlock) (grammar : GrammarId) : Except String ParsedHtmlBlock := Id.run do
  let lines := (b.text.splitOn "\n").toArray
  let indentOf := fun (l : String) => l.utf8ByteSize - (trimStartStr l).utf8ByteSize
  let skip := fun (l : String) => (trimStr l).isEmpty || (trimStartStr l).startsWith "// "
  let mut minBase : Option Nat := none
  for l in lines do
    if !skip l then
      let ind := indentOf l
      match minBase with
      | none => minBase := some ind
      | some m => if ind < m then minBase := some ind
  let some base := minBase
    | return .error s!"spec.html:{b.line}: empty grammar block"

  let mut rules : Array (Rule × Array String) := #[]
  let mut fmtIgnoreVec : Array Nat := #[]
  let mut nextFmtIgnore := false

  for k in [0:lines.size] do
    let ln := lines[k]!
    let lineNo := b.line + k
    if (trimStartStr ln).startsWith "// " then
      if trimStr ln != "// emu-format ignore" then
        return .error s!"spec.html:{lineNo}: unknown comment {trimStr ln}"
      nextFmtIgnore := true
      continue
    if (trimStr ln).isEmpty then
      continue
    if ln.endsWith " " || ln.endsWith "\t" then
      return .error s!"spec.html:{lineNo}: trailing whitespace"
    let ind := indentOf ln
    let t := trimStartStr ln
    if ind == base then
      let (lhs, params, colons, isOneOf) ← match parseHeading t with
        | .ok h => pure h
        | .error e => return .error s!"spec.html:{lineNo}: {e}"
      if nextFmtIgnore then
        fmtIgnoreVec := fmtIgnoreVec.push rules.size
        nextFmtIgnore := false
      let body := if isOneOf then RuleBody.oneOf [] else RuleBody.alts []
      let headRaw := substrBytes ln base ln.utf8ByteSize
      rules := rules.push ({ grammar, lhs, params, colons, body }, #[headRaw])
      continue
    if nextFmtIgnore then
      return .error s!"spec.html:{lineNo}: formatter comment before alternative"
    if rules.isEmpty then
      return .error s!"spec.html:{lineNo}: alternative before rule heading"
    if ind != base + 2 then
      return .error s!"spec.html:{lineNo}: alt indent {ind - base} != 2"
    let lastIdx := rules.size - 1
    let (r, rawLines) := rules[lastIdx]!
    let rawLines' := rawLines.push (substrBytes ln base ln.utf8ByteSize)
    let r' ← match r.body with
      | .alts alts =>
        match parseAlt t with
        | .ok alt => pure { r with body := .alts (alts ++ [alt]) }
        | .error e => return .error s!"spec.html:{lineNo}: {e}"
      | .oneOf rows =>
        let rowAction : GramM (List Terminal) := do
          let mut row : Array Terminal := #[]
          while true do
            let some term ← curTerminal
              | throw s!"expected terminal in `{t}`"
            row := row.push term
            if ← curEnd then
              break
            curExpect " "
          return row.toList
        match rowAction.run (GramCur.ofStr t) with
        | .ok (row, _) => pure { r with body := .oneOf (rows ++ [row]) }
        | .error e => return .error s!"spec.html:{lineNo}: {e}"
    rules := rules.set! lastIdx (r', rawLines')

  let outRules : Array (Rule × String) := rules.map fun (r, ls) => (r, "\n".intercalate ls.toList)
  let ruleTexts : Array String := outRules.map (·.2)
  let formatted ← match formatBlock base fmtIgnoreVec ruleTexts with
    | .ok f => pure f
    | .error e => return .error e
  if formatted != b.text then
    return .error s!"spec.html:{b.line}: irregular blank lines or closing tag indent in block"
  return .ok { indent := base, fmtIgnore := fmtIgnoreVec, rules := outRules }

-- ============================================================================
-- Bootstrap & Bidirectional Check
-- ============================================================================

structure GrammarStats where
  htmlBlocks : Nat
  spectecBlocks : Nat
  spectecOnlyBlocks : Nat
  totalRules : Nat
  ruleOverrides : Nat
  deriving Repr, Inhabited

def bootstrapGrammar (spec : Spec) (html : HtmlSpec) : Except String (GrammarMeta × GrammarStats) := Id.run do
  let mut rulesByKey : Std.TreeMap (GrammarId × String) Rule := {}
  let mut blocks : Array BlockDef := #[]
  for f in spec.files do
    for item in f.items do
      match item with
      | .rule r =>
        if rulesByKey.contains (r.grammar, r.lhs) then
          return .error s!"duplicate rule {reprStr r.grammar} {r.lhs}"
        rulesByKey := rulesByKey.insert (r.grammar, r.lhs) r
      | .block b => blocks := blocks.push b
      | _ => pure ()

  let mut gmeta : GrammarMeta := {}
  let mut cnt : Std.TreeMap String Nat := {}
  let mut totalRules := 0
  let mut htmlBlocks := 0
  let mut spectecOnlyBlocks := 0

  for b in blocks do
    let k := cnt.getD b.clause 0
    cnt := cnt.insert b.clause (k + 1)
    let key := ItemKey.new b.clause k
    if b.grammar == .json then
      gmeta := { gmeta with spectecOnlyBlocks := gmeta.spectecOnlyBlocks.insert key b.grammar }
      spectecOnlyBlocks := spectecOnlyBlocks + 1
      totalRules := totalRules + b.rules.length
      continue
    let some hb := html.blockByClauseK b.clause k
      | return .error s!"missing HTML <emu-grammar type=\"definition\"> for {key.fmtRef}"
    let parsed ← match parseHtmlBlock hb b.grammar with
      | .ok p => pure p
      | .error e => return .error e
    htmlBlocks := htmlBlocks + 1
    gmeta := { gmeta with blocks := gmeta.blocks.insert key {
      key
      grammar := b.grammar
      indent := parsed.indent
      fmtIgnore := parsed.fmtIgnore
    } }
    let bRules := b.rules.toArray
    if parsed.rules.size != bRules.size then
      return .error s!"{key.fmtRef} rule count mismatch: html {parsed.rules.size} vs spectec {bRules.size}"
    for idx in [0:bRules.size] do
      let lhs := bRules[idx]!
      let (hr, rawHr) := parsed.rules[idx]!
      if hr.lhs != lhs then
        return .error s!"{key.fmtRef} rule LHS mismatch: html {hr.lhs} vs spectec {lhs}"
      let some sr := rulesByKey.get? (b.grammar, lhs)
        | return .error s!"SpecTec missing rule {b.grammar.asStr} |{lhs}|"
      totalRules := totalRules + 1
      let rendered ← match renderRuleExact sr with
        | .ok s => pure s
        | .error e => return .error e
      if rendered != rawHr || hr != sr then
        let stText := trimEndStr (printRule sr)
        gmeta := { gmeta with overrides := gmeta.overrides.insert (key, lhs) {
          key
          grammar := b.grammar
          lhs
          spectecRule := stText
          htmlRule := rawHr
        } }

  let stats : GrammarStats := {
    htmlBlocks
    spectecBlocks := blocks.size
    spectecOnlyBlocks
    totalRules
    ruleOverrides := gmeta.overrides.size
  }
  return .ok (gmeta, stats)

def renderGrammarSplices (spec : Spec) (html : HtmlSpec) (gmeta : GrammarMeta) :
    Except String (Array SpliceItem × Std.TreeSet ItemKey × Std.TreeSet (ItemKey × String) × Std.TreeSet ItemKey) := Id.run do
  let mut rulesByKey : Std.TreeMap (GrammarId × String) Rule := {}
  let mut blocks : Array BlockDef := #[]
  for f in spec.files do
    for item in f.items do
      match item with
      | .rule r => rulesByKey := rulesByKey.insert (r.grammar, r.lhs) r
      | .block b => blocks := blocks.push b
      | _ => pure ()

  let mut usedBlocks : Std.TreeSet ItemKey := {}
  let mut usedOverrides : Std.TreeSet (ItemKey × String) := {}
  let mut usedSpectecOnly : Std.TreeSet ItemKey := {}
  let mut splices : Array SpliceItem := #[]
  let mut cnt : Std.TreeMap String Nat := {}

  for b in blocks do
    let k := cnt.getD b.clause 0
    cnt := cnt.insert b.clause (k + 1)
    let key := ItemKey.new b.clause k
    if let some og := gmeta.spectecOnlyBlocks.get? key then
      if og != b.grammar then
        return .error s!"{key.fmtRef} spectec_only grammar mismatch"
      for lhs in b.rules do
        if !rulesByKey.contains (b.grammar, lhs) then
          return .error s!"{key.fmtRef} missing rule |{lhs}|"
      usedSpectecOnly := usedSpectecOnly.insert key
      continue
    let some layout := gmeta.blocks.get? key
      | return .error s!"grammar-meta missing block {key.fmtRef}"
    if layout.grammar != b.grammar then
      return .error s!"grammar-meta {key.fmtRef} grammar mismatch"
    usedBlocks := usedBlocks.insert key
    let some hb := html.blockByClauseK b.clause k
      | return .error s!"spec.html missing grammar block {key.fmtRef}"
    let mut rtexts : Array String := Array.mkEmpty b.rules.length
    for lhs in b.rules do
      let some sr := rulesByKey.get? (b.grammar, lhs)
        | return .error s!"SpecTec missing rule {b.grammar.asStr} |{lhs}|"
      if let some ov := gmeta.overrides.get? (key, lhs) then
        if ov.grammar != b.grammar then
          return .error s!"rule override {key.fmtRef} |{lhs}| grammar mismatch"
        let actualSt := trimEndStr (printRule sr)
        if actualSt != ov.spectecRule then
          return .error s!"rule override {key.fmtRef} |{lhs}| stale: SpecTec differs from @@spectec"
        usedOverrides := usedOverrides.insert (key, lhs)
        rtexts := rtexts.push ov.htmlRule
      else
        let rendered ← match renderRuleExact sr with
          | .ok s => pure s
          | .error e => return .error e
        rtexts := rtexts.push rendered
    let body ← match formatBlock layout.indent layout.fmtIgnore rtexts with
      | .ok bd => pure bd
      | .error e => return .error e
    splices := splices.push {
      start := hb.span.1
      end_ := hb.span.2
      text := body
      label := s!"grammar {key.fmtRef}"
    }

  return .ok (splices, usedBlocks, usedOverrides, usedSpectecOnly)

def checkGrammarBackward (spec : Spec) (html : HtmlSpec) (gmeta : GrammarMeta) : Except String GrammarStats := Id.run do
  let mut spectecRules : Std.TreeMap (GrammarId × String) Rule := {}
  let mut spectecBlocks : Array BlockDef := #[]
  for f in spec.files do
    for item in f.items do
      match item with
      | .rule r => spectecRules := spectecRules.insert (r.grammar, r.lhs) r
      | .block b => spectecBlocks := spectecBlocks.push b
      | _ => pure ()

  -- 1. Parse all HTML blocks back into Rules using grammar-meta.
  let mut reconRules : Std.TreeMap (GrammarId × String) Rule := {}
  let mut cnt : Std.TreeMap String Nat := {}
  let mut usedBlocks : Std.TreeSet ItemKey := {}
  let mut usedOverrides : Std.TreeSet (ItemKey × String) := {}

  for hb in html.blocks do
    let key := ItemKey.new hb.clause hb.clauseK
    let k := cnt.getD hb.clause 0
    cnt := cnt.insert hb.clause (k + 1)
    if k != hb.clauseK then
      return .error s!"{key.fmtRef} unexpected clause_k {hb.clauseK} vs {k}"
    let some layout := gmeta.blocks.get? key
      | return .error s!"grammar-meta missing HTML block {key.fmtRef}"
    usedBlocks := usedBlocks.insert key
    let parsed ← match parseHtmlBlock hb layout.grammar with
      | .ok p => pure p
      | .error e => return .error e
    if parsed.indent != layout.indent || parsed.fmtIgnore != layout.fmtIgnore then
      return .error s!"{key.fmtRef} block layout differs between spec.html and grammar-meta"
    for (hr, rawHr) in parsed.rules do
      let lhs := hr.lhs
      let finalRule ←
        if let some ov := gmeta.overrides.get? (key, lhs) then
          if ov.grammar != layout.grammar then
            return .error s!"override {key.fmtRef} |{lhs}| grammar mismatch"
          if rawHr != ov.htmlRule then
            return .error s!"{key.fmtRef} |{lhs}| in spec.html differs from @@html in override"
          let src := s!"grammar {ov.grammar.asStr}\n\n{ov.spectecRule}\n\n"
          let sf ← match parseStr "override.spectec" src with
            | .ok s => pure s
            | .error e => return .error e
          let mut found : Option Rule := none
          for it in sf.items do
            if let .rule r := it then
              found := some r
          usedOverrides := usedOverrides.insert (key, lhs)
          match found with
          | some r => pure r
          | none => return .error s!"override {key.fmtRef} |{lhs}| failed to parse rule"
        else
          let ser ← match renderRuleExact hr with
            | .ok s => pure s
            | .error e => return .error e
          if ser != rawHr then
            return .error s!"{key.fmtRef} |{lhs}| non-overridden rule failed grammarkdown roundtrip:\n  html: {rustDebugStr rawHr}\n  prnt: {rustDebugStr ser}"
          pure hr
      if reconRules.contains (layout.grammar, lhs) then
        return .error s!"duplicate reconstructed rule {layout.grammar.asStr} |{lhs}|"
      reconRules := reconRules.insert (layout.grammar, lhs) finalRule

  -- 2. Compare reconstructed rules against non-json SpecTec rules.
  for ((g, lhs), sr) in spectecRules do
    if g == .json then
      continue
    let some rr := reconRules.get? (g, lhs)
      | return .error s!"SpecTec rule {g.asStr} |{lhs}| not found in spec.html"
    if rr != sr then
      return .error s!"rule {g.asStr} |{lhs}| reconstructed from spec.html differs from SpecTec AST"
  for ((g, lhs), _) in reconRules do
    if !spectecRules.contains (g, lhs) then
      return .error s!"spec.html rule {g.asStr} |{lhs}| not found in SpecTec"

  -- 3. Forward splice check & byte-for-byte comparison with spec.html blocks.
  let (splices, fwdBlocks, fwdOverrides, fwdOnly) ← match renderGrammarSplices spec html gmeta with
    | .ok res => pure res
    | .error e => return .error e

  let mut definedBlocks : Std.TreeSet ItemKey := {}
  for (k, _) in gmeta.blocks do definedBlocks := definedBlocks.insert k
  let mut definedOverrides : Std.TreeSet (ItemKey × String) := {}
  for (k, _) in gmeta.overrides do definedOverrides := definedOverrides.insert k
  let mut definedOnly : Std.TreeSet ItemKey := {}
  for (k, _) in gmeta.spectecOnlyBlocks do definedOnly := definedOnly.insert k

  if let .error e := checkAllUsed definedBlocks usedBlocks "grammar block (backward)" then return .error e
  if let .error e := checkAllUsed definedBlocks fwdBlocks "grammar block (forward)" then return .error e
  if let .error e := checkAllUsed definedOverrides usedOverrides "grammar override (backward)" then return .error e
  if let .error e := checkAllUsed definedOverrides fwdOverrides "grammar override (forward)" then return .error e
  if let .error e := checkAllUsed definedOnly fwdOnly "spectec_only grammar block" then return .error e

  if splices.size != html.blocks.size then
    return .error s!"forward rendered {splices.size} blocks, spec.html has {html.blocks.size}"
  for idx in [0:splices.size] do
    let sp := splices[idx]!
    let hb := html.blocks[idx]!
    if (sp.start, sp.end_) != hb.span || sp.text != hb.text then
      return .error s!"{sp.label} (spec.html:{hb.line}) forward text differs from spec.html"

  return .ok {
    htmlBlocks := html.blocks.size
    spectecBlocks := spectecBlocks.size
    spectecOnlyBlocks := gmeta.spectecOnlyBlocks.size
    totalRules := spectecRules.size
    ruleOverrides := gmeta.overrides.size
  }

end Tools.SpecTecHtml
