module

@[expose] public section

namespace Tools.Test262Runner.Frontmatter

/-- When a negative test is expected to fail. -/
inductive Phase where
  /-- While parsing, including early errors (`parse`, or the older `early`). -/
  | parse
  /-- While resolving module imports (`resolution`). -/
  | resolution
  /-- While evaluating (`runtime`). -/
  | runtime
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `negative:`: the phase and the constructor name of the expected error. -/
structure Negative where
  phase : Phase
  errorType : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The metadata the runner uses. -/
structure Frontmatter where
  flags : Array String := #[]
  features : Array String := #[]
  includes : Array String := #[]
  negative : Option Negative := none
  deriving Repr, BEq, DecidableEq, Inhabited

def Frontmatter.hasFlag (fm : Frontmatter) (flag : String) : Bool :=
  fm.flags.contains flag

def trimWs (s : String) : String :=
  ((s.dropWhile Char.isWhitespace).dropEndWhile Char.isWhitespace).toString

def trimEndWs (s : String) : String :=
  (s.dropEndWhile Char.isWhitespace).toString

def startsWithWs (s : String) : Bool :=
  !(s.takeWhile Char.isWhitespace).isEmpty

def trimQuotes (s : String) : String :=
  let isQuote := fun (c : Char) => c == '"' || c == '\''
  ((s.dropWhile isQuote).dropEndWhile isQuote).toString

def splitOnce (s : String) (sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | [] | [_] => none
  | first :: rest => some (first, sep.intercalate rest)

def stripPrefix? (s pre : String) : Option String :=
  if s.startsWith pre then
    some (s.drop pre.length).toString
  else
    none

def stripSuffix? (s suf : String) : Option String :=
  if s.endsWith suf then
    some (s.dropEnd suf.length).toString
  else
    none

/-- `[a, b, c]` (possibly empty). -/
def inlineList (value : String) : Except String (Array String) := do
  let err := s!"unterminated list \"{value}\""
  let some afterOpen := stripPrefix? value "["
    | throw err
  let beforeComment := (afterOpen.splitOn "#").headD ""
  let trimmed := trimEndWs beforeComment
  let some inner := stripSuffix? trimmed "]"
    | throw err
  let mut out : Array String := #[]
  for part in inner.splitOn "," do
    let item := trimQuotes (trimWs part)
    if !item.isEmpty then
      out := out.push item
  return out

/-- Indented `- item` lines. -/
def blockList (lines : Array String) : Array String := Id.run do
  let mut out : Array String := #[]
  for l in lines do
    if let some rest := stripPrefix? (trimWs l) "-" then
      let item := trimQuotes (trimWs rest)
      if !item.isEmpty then
        out := out.push item
  return out

/-- Parse the frontmatter of `source`. A test without one has empty metadata. -/
def parse (source : String) : Except String Frontmatter := do
  let some (_, body) := splitOnce source "/*---"
    | return {}
  let some (inner, _) := splitOnce body "---*/"
    | throw "unterminated frontmatter"
  -- YAML line breaks: LF, CRLF and a lone CR (some tests use CR only).
  let lines := ((inner.replace "\r" "\n").splitOn "\n").toArray
  let mut fm : Frontmatter := {}
  let mut negativePhase : Option Phase := none
  let mut negativeType : Option String := none
  let mut hasNegative : Bool := false
  let mut i : Nat := 0
  while i < lines.size do
    let line := lines[i]!
    i := i + 1
    if (trimWs line).isEmpty || startsWithWs line then
      continue
    let some (rawKey, rawVal) := splitOnce line ":"
      | continue
    let key := trimWs rawKey
    let value := trimWs rawVal
    let mut nested : Array String := #[]
    while i < lines.size && ((trimWs lines[i]!).isEmpty || startsWithWs lines[i]!) do
      nested := nested.push lines[i]!
      i := i + 1
    if key == "flags" || key == "features" || key == "includes" then
      let items ←
        if value.startsWith "[" then
          inlineList value
        else if value.isEmpty then
          pure (blockList nested)
        else
          throw s!"{key}: expected a list, got \"{value}\""
      if key == "flags" then
        fm := { fm with flags := items }
      else if key == "features" then
        fm := { fm with features := items }
      else
        fm := { fm with includes := items }
    else if key == "negative" then
      hasNegative := true
      for l in nested do
        if let some (nk, nv) := splitOnce (trimWs l) ":" then
          let v := trimWs nv
          match trimWs nk with
          | "phase" =>
            let p ← match v with
              | "parse" | "early" => pure Phase.parse
              | "resolution" => pure Phase.resolution
              | "runtime" => pure Phase.runtime
              | _ => throw s!"negative: unknown phase \"{v}\""
            negativePhase := some p
          | "type" => negativeType := some v
          | _ => pure ()
  if hasNegative then
    match negativePhase, negativeType with
    | some phase, some errorType =>
      fm := { fm with negative := some { phase, errorType } }
    | _, _ => throw "negative: needs a phase and a type"
  return fm

end Tools.Test262Runner.Frontmatter
