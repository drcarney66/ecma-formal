module

public import Tools.SpecTec.Ast

@[expose] public section

/-!
# Lexer for ECMA-262 SpecTec `.spectec` files

Operates directly on UTF-8 `ByteArray` indices.
-/

namespace Tools.SpecTec.Lexer

open Tools.SpecTec

def KEYWORDS : Array String := #[
  "alg", "and", "annot", "anyCodePoint", "assert", "assert_if", "block", "butnot", "by", "call_at",
  "captures", "checked_jobs", "child", "child_of", "children", "choice", "clause", "clause_prods",
  "clause_props", "closure", "cmethod", "code", "completion", "component", "cover", "cp", "cu", "data",
  "def", "default", "defined", "desc", "dfn", "do", "doc", "early", "early_syntax_error", "either", "else",
  "else_if", "empty", "enum", "eq", "err", "excl", "extern", "fails", "false", "field", "fields",
  "for_children", "for_children_of", "for_each", "for_each_rec", "for_index", "for_keys", "for_range",
  "form", "frac", "from", "goal", "grammar", "grammar_alt", "groupNumberAtMostCount", "header", "hex",
  "idContinue", "idStart", "if", "if_else", "if_inline", "imethod", "in", "incl", "info", "init",
  "interval", "intrinsic", "is", "keys", "kind", "leadSurrogate", "let", "lines", "link", "list",
  "lookahead", "many", "math", "method", "modulo", "must_cover", "mvAbove10FFFF", "mvAtMost10FFFF",
  "mvLead", "mvNonSurrogate", "mvTrail", "nan", "nan_f", "nan_z", "neg", "neither", "new",
  "new_target", "no", "noLT", "none", "not", "not_applied", "not_in", "note", "nt", "null", "num",
  "num_f", "num_n", "num_z", "obj", "of", "one", "one_of", "onlyIf", "op", "opt", "or", "order",
  "param", "params", "pass", "perform", "plain", "plus", "pred", "prods", "props", "push", "raw",
  "realm", "record", "ref", "remove", "remove_restore", "repeat", "repeat_n", "repeat_until",
  "repeat_while", "rest", "resume", "resume_let", "resume_top", "resumed_with", "ret", "retired",
  "return", "rev", "row", "rows", "rule", "rules_applied", "sat", "schema", "sdo", "sdo_row", "semi", "seq",
  "set", "set_code_state", "sig", "slot", "slots", "some", "sort", "sort_alias", "step", "steps", "stmt", "subject", "super", "supplemental", "suspend", "symbols", "syntax", "syntax_error",
  "syntax_error_ins", "table", "table_step", "test", "text", "that", "thead", "then", "this",
  "this_node", "this_value", "throw", "times", "to", "trailSurrogate", "true", "ty", "undefined",
  "unless", "unreachable", "val", "var", "vars", "where"
]

def bsearchKw (s : String) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo ≥ hi then false
    else
      let mid := (lo + hi) / 2
      let k := KEYWORDS[mid]!
      if s == k then true
      else if s < k then bsearchKw s fuel lo mid
      else bsearchKw s fuel (mid + 1) hi

def isKeyword (s : String) : Bool :=
  bsearchKw s KEYWORDS.size 0 KEYWORDS.size

@[inline] def isIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

@[inline] def isIdentCont (c : Char) : Bool :=
  isIdentStart c || ('0' ≤ c && c ≤ '9')

@[inline] def isPrimStart (c : Char) : Bool :=
  isIdentStart c || c == '𝔽' || c == 'ℝ' || c == 'ℤ'

@[inline] def isPrimCont (c : Char) : Bool :=
  isIdentCont c || c == '𝔽' || c == 'ℝ' || c == 'ℤ'

@[inline] def isClauseChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.' || c == '%' || c == '/'

inductive TokKind where
  | ident (name : String) (quoted : Bool)
  | prim (name : String)
  | clause (name : String)
  | field (name : String)
  | enum_ (name : String)
  | prod (name : String)
  | table (name : String)
  | nt (name : String) (args : List NtArg)
  | bnd (name : String)
  | str (val : String)
  | int (val : UInt64)
  | hashIdx (idx : Nat)
  | hashLabel
  | arrow
  | dotDot
  | colons3
  | colons2
  | le
  | ge
  | eqEq
  | ne
  | lBrace
  | rBrace
  | lParen
  | rParen
  | lBracket
  | rBracket
  | colon
  | semi
  | comma
  | dot
  | eq
  | lt
  | gt
  | plus
  | minus
  | star
  | slash
  | caret
  | quest
  | bang
  | tilde
  | pipe
  | amp
  | inf
  | eof
  deriving Repr, BEq, DecidableEq, Inhabited

structure Token where
  kind : TokKind
  line : Nat
  col : Nat
  deriving Repr, BEq, Inhabited

structure LexOut where
  headerComment : Option String
  tokens : Array Token
  deriving Repr, Inhabited

structure Scanner where
  bytes : ByteArray
  pos : Nat := 0
  line : Nat := 1
  col : Nat := 1

@[inline] def utf8DecodeAt (bytes : ByteArray) (pos : Nat) : Option (Char × Nat) :=
  if pos < bytes.size then
    let b0 := bytes[pos]!.toNat
    if b0 < 0x80 then
      some (Char.ofNat b0, 1)
    else if b0 < 0xE0 then
      if pos + 1 < bytes.size then
        let b1 := bytes[pos + 1]!.toNat
        some (Char.ofNat (((b0 &&& 0x1F) <<< 6) ||| (b1 &&& 0x3F)), 2)
      else none
    else if b0 < 0xF0 then
      if pos + 2 < bytes.size then
        let b1 := bytes[pos + 1]!.toNat
        let b2 := bytes[pos + 2]!.toNat
        some (Char.ofNat (((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6) ||| (b2 &&& 0x3F)), 3)
      else none
    else
      if pos + 3 < bytes.size then
        let b1 := bytes[pos + 1]!.toNat
        let b2 := bytes[pos + 2]!.toNat
        let b3 := bytes[pos + 3]!.toNat
        some (Char.ofNat (((b0 &&& 0x07) <<< 18) ||| ((b1 &&& 0x3F) <<< 12) ||| ((b2 &&& 0x3F) <<< 6) ||| (b3 &&& 0x3F)), 4)
      else none
  else
    none

@[inline] def Scanner.peek (s : Scanner) : Option Char :=
  match utf8DecodeAt s.bytes s.pos with
  | some (c, _) => some c
  | none => none

@[inline] def Scanner.bump (s : Scanner) : Option (Char × Scanner) :=
  match utf8DecodeAt s.bytes s.pos with
  | none => none
  | some (ch, w) =>
    let pos' := s.pos + w
    if ch == '\n' then
      some (ch, { s with pos := pos', line := s.line + 1, col := 1 })
    else
      some (ch, { s with pos := pos', col := s.col + 1 })

@[inline] def Scanner.bumpN (s : Scanner) (n : Nat) : Scanner :=
  let rec go (cur : Scanner) : Nat → Scanner
    | 0 => cur
    | k + 1 =>
      match cur.bump with
      | some (_, next) => go next k
      | none => cur
  go s n

@[inline] def Scanner.startsWith2 (s : Scanner) (b0 b1 : UInt8) : Bool :=
  s.pos + 1 < s.bytes.size && s.bytes[s.pos]! == b0 && s.bytes[s.pos + 1]! == b1

@[inline] def Scanner.startsWith3 (s : Scanner) (b0 b1 b2 : UInt8) : Bool :=
  s.pos + 2 < s.bytes.size && s.bytes[s.pos]! == b0 && s.bytes[s.pos + 1]! == b1 && s.bytes[s.pos + 2]! == b2

@[inline] def Scanner.startsWithLabel (s : Scanner) : Bool :=
  s.pos + 4 < s.bytes.size &&
  s.bytes[s.pos]! == 'l'.toUInt8 &&
  s.bytes[s.pos + 1]! == 'a'.toUInt8 &&
  s.bytes[s.pos + 2]! == 'b'.toUInt8 &&
  s.bytes[s.pos + 3]! == 'e'.toUInt8 &&
  s.bytes[s.pos + 4]! == 'l'.toUInt8 &&
  !(match utf8DecodeAt s.bytes (s.pos + 5) with
    | some (c, _) => isIdentCont c
    | none => false)

@[inline] def Scanner.sliceStr (s : Scanner) (start stop : Nat) : String :=
  String.fromUTF8! (s.bytes.extract start stop)

@[inline] def Scanner.err (s : Scanner) (msg : String) : String :=
  s!"line {s.line}:{s.col}: {msg}"

@[inline] def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 12

@[inline] def isUnicodeWs (c : Char) : Bool :=
  isAsciiWs c || c.toNat == 11 || c.toNat == 0x85 || c.toNat == 0xA0 ||
  c.toNat == 0x1680 || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) ||
  c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x202F ||
  c.toNat == 0x205F || c.toNat == 0x3000

partial def skipWsAndComments (s : Scanner) (leading : Option String) (atStart : Bool) : Scanner × Option String :=
  let rec skipWs (cur : Scanner) : Scanner :=
    match cur.peek with
    | some c =>
      if isAsciiWs c then
        match cur.bump with
        | some (_, next) => skipWs next
        | none => cur
      else cur
    | none => cur
  let rec skipToEol (cur : Scanner) : Scanner :=
    match cur.peek with
    | some c =>
      if c == '\n' then cur
      else
        match cur.bump with
        | some (_, next) => skipToEol next
        | none => cur
    | none => cur
  let rec loop (cur : Scanner) (lead : Option String) (first : Bool) : Scanner × Option String :=
    let cur := skipWs cur
    if cur.startsWith2 '-'.toUInt8 '-'.toUInt8 then
      let start := cur.pos
      let after := skipToEol cur
      let endPos :=
        if after.pos > start && after.bytes[after.pos - 1]! == '\r'.toUInt8 then
          after.pos - 1
        else
          after.pos
      let text := cur.sliceStr start endPos
      let lead' := if first && lead.isNone then some text else lead
      loop after lead' false
    else
      (cur, lead)
  loop s leading atStart

def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

partial def readUnicodeEsc (s : Scanner) (acc : Nat) (hasDigits : Bool) : Except String (Char × Scanner) := do
  match s.bump with
  | none => .error (s.err "unclosed \\u{...}")
  | some ('}', s') =>
    if !hasDigits then
      .error (s'.err "invalid hex in \\u{...}")
    else if acc ≤ 0x10FFFF && !(0xD800 ≤ acc && acc ≤ 0xDFFF) then
      .ok (Char.ofNat acc, s')
    else
      .error (s'.err "invalid Unicode scalar in \\u{...}")
  | some (hc, s') =>
    match hexDigitVal hc with
    | none => .error (s'.err "invalid hex in \\u{...}")
    | some d =>
      let acc' := acc * 16 + d
      if acc' > 0xFFFFFFFF then
        .error (s'.err "invalid hex in \\u{...}")
      else
        readUnicodeEsc s' acc' true

partial def readStringLoop (s : Scanner) (out : String) : Except String (String × Scanner) := do
  match s.bump with
  | none => .error (s.err "unterminated string literal")
  | some ('"', s') => .ok (out, s')
  | some ('\\', s') =>
    match s'.bump with
    | none => .error (s'.err "unterminated escape")
    | some ('\\', s2) => readStringLoop s2 (out.push '\\')
    | some ('"', s2) => readStringLoop s2 (out.push '"')
    | some ('n', s2) => readStringLoop s2 (out.push '\n')
    | some ('r', s2) => readStringLoop s2 (out.push '\r')
    | some ('t', s2) => readStringLoop s2 (out.push '\t')
    | some ('u', s2) =>
      match s2.bump with
      | some ('{', s3) =>
        let (ch, s4) ← readUnicodeEsc s3 0 false
        readStringLoop s4 (out.push ch)
      | some (_, s3) => .error (s3.err "expected '{' in \\u{...}")
      | none => .error (s2.err "expected '{' in \\u{...}")
    | some (esc, s2) => .error (s2.err s!"unknown escape \\{esc}")
  | some (c, s') =>
    readStringLoop s' (out.push c)

def readString (s : Scanner) : Except String (String × Scanner) := do
  match s.bump with
  | some ('"', s') => readStringLoop s' ""
  | some (_, s') => .error (s'.err "expected '\"'")
  | none => .error (s.err "expected '\"'")

partial def readBareIdent (s : Scanner) : String × Scanner :=
  let start := s.pos
  let s1 := match s.bump with | some (_, next) => next | none => s
  let rec loop (cur : Scanner) : Scanner :=
    match cur.peek with
    | some c =>
      if isIdentCont c then
        match cur.bump with
        | some (_, next) => loop next
        | none => cur
      else cur
    | none => cur
  let sEnd := loop s1
  (s.sliceStr start sEnd.pos, sEnd)

partial def tryLexField (s : Scanner) : Option (String × Scanner) :=
  if !s.startsWith2 '['.toUInt8 '['.toUInt8 then
    none
  else
    let afterStart := s.pos + 2
    let rec scan (p : Nat) (charCnt : Nat) : Option (Nat × Nat) :=
      match utf8DecodeAt s.bytes p with
      | none => none
      | some (ch, w) =>
        if ch == '[' || ch == '\n' || ch == '\r' then
          none
        else if ch == ']' then
          if p > afterStart && p + 1 < s.bytes.size && s.bytes[p + 1]! == ']'.toUInt8 then
            some (p, charCnt)
          else
            none
        else
          scan (p + w) (charCnt + 1)
    match scan afterStart 0 with
    | none => none
    | some (endPos, charCnt) =>
      let name := s.sliceStr afterStart endPos
      let s' := { s with pos := endPos + 2, col := s.col + 2 + charCnt + 2 }
      some (name, s')

partial def tryLexEnum (s : Scanner) : Option (String × Scanner) :=
  if s.pos >= s.bytes.size || s.bytes[s.pos]! != '~'.toUInt8 then
    none
  else
    let afterStart := s.pos + 1
    let rec scan (p : Nat) (charCnt : Nat) : Option (Nat × Nat) :=
      match utf8DecodeAt s.bytes p with
      | none => none
      | some (ch, w) =>
        if ch == '~' then
          if p > afterStart then some (p, charCnt) else none
        else if ch.isAlphanum || ch == '_' || ch == '-' || ch == '+' then
          scan (p + w) (charCnt + 1)
        else
          none
    match scan afterStart 0 with
    | none => none
    | some (endPos, charCnt) =>
      let name := s.sliceStr afterStart endPos
      let s' := { s with pos := endPos + 1, col := s.col + 1 + charCnt + 1 }
      some (name, s')

partial def skipSpaces (s : Scanner) : Scanner :=
  match s.peek with
  | some ' ' =>
    match s.bump with
    | some (_, next) => skipSpaces next
    | none => s
  | _ => s

partial def lexNtArgs (s : Scanner) (acc : Array NtArg) : Except String (List NtArg × Scanner) := do
  let s1 := skipSpaces s
  let (sgn, s2) ←
    match s1.bump with
    | some ('+', next) => .ok (ParamSign.plus, next)
    | some ('~', next) => .ok (ParamSign.tilde, next)
    | some ('?', next) => .ok (ParamSign.quest, next)
    | some (_, next) => .error (next.err "expected +, ~, or ? in nonterminal args")
    | none => .error (s1.err "expected +, ~, or ? in nonterminal args")
  let (argName, s3) ←
    if s2.startsWith2 '#'.toUInt8 '"'.toUInt8 then
      match s2.bump with
      | some (_, next) => readString next
      | none => .error (s2.err "expected '\"'")
    else
      match s2.peek with
      | some c =>
        if isIdentStart c then
          .ok (readBareIdent s2)
        else
          .error (s2.err "expected param name in nonterminal args")
      | none => .error (s2.err "expected param name in nonterminal args")
  let acc' := acc.push { param := argName, sign := sgn }
  let s4 := skipSpaces s3
  match s4.bump with
  | some (',', s5) => lexNtArgs s5 acc'
  | some (']', s5) => .ok (acc'.toList, s5)
  | some (_, s5) => .error (s5.err "expected ',' or ']' in nonterminal args")
  | none => .error (s4.err "expected ',' or ']' in nonterminal args")

partial def lexNt (s : Scanner) : Except String ((String × List NtArg) × Scanner) := do
  let s1 := match s.bump with | some (_, next) => next | none => s
  let (name, s2) ←
    if s1.startsWith2 '#'.toUInt8 '"'.toUInt8 then
      match s1.bump with
      | some (_, next) => readString next
      | none => .error (s1.err "expected '\"'")
    else
      let start := s1.pos
      let rec scanNtName (cur : Scanner) : Scanner :=
        match cur.peek with
        | some c =>
          if isIdentCont c then
            match cur.bump with
            | some (_, next) => scanNtName next
            | none => cur
          else cur
        | none => cur
      let sAfter := scanNtName s1
      if sAfter.pos == start then
        .error (sAfter.err "expected nonterminal name after '|'")
      else
        .ok (s1.sliceStr start sAfter.pos, sAfter)
  let (args, s3) ←
    if s2.peek == some '[' then
      match s2.bump with
      | some (_, next) => lexNtArgs next #[]
      | none => .ok ([], s2)
    else
      .ok ([], s2)
  match s3.bump with
  | some ('|', s4) => .ok ((name, args), s4)
  | some (_, s4) => .error (s4.err "expected closing '|' for nonterminal")
  | none => .error (s3.err "expected closing '|' for nonterminal")

partial def readDigitsNat (s : Scanner) (acc : Nat) : Nat × Scanner :=
  match s.peek with
  | some c =>
    if '0' ≤ c && c ≤ '9' then
      match s.bump with
      | some (_, next) => readDigitsNat next (acc * 10 + (c.toNat - '0'.toNat))
      | none => (acc, s)
    else
      (acc, s)
  | none => (acc, s)

partial def lexAllLoop (s : Scanner) (headerComment : Option String) (tokens : Array Token) (atStart : Bool) : Except String LexOut := do
  let (s1, headerComment') := skipWsAndComments s headerComment atStart
  let line := s1.line
  let col := s1.col
  match s1.peek with
  | none =>
    let tokens' := tokens.push { kind := .eof, line, col }
    .ok { headerComment := headerComment', tokens := tokens' }
  | some ch =>
    let (kind, s2) ←
      if ch == '"' then
        let (str, next) ← readString s1
        .ok (TokKind.str str, next)
      else if ch == '[' then
        match tryLexField s1 with
        | some (f, next) => .ok (TokKind.field f, next)
        | none => .ok (TokKind.lBracket, s1.bumpN 1)
      else if ch == ']' then
        .ok (TokKind.rBracket, s1.bumpN 1)
      else if ch == '{' then
        .ok (TokKind.lBrace, s1.bumpN 1)
      else if ch == '}' then
        .ok (TokKind.rBrace, s1.bumpN 1)
      else if ch == '(' then
        .ok (TokKind.lParen, s1.bumpN 1)
      else if ch == ')' then
        .ok (TokKind.rParen, s1.bumpN 1)
      else if ch == ';' then
        .ok (TokKind.semi, s1.bumpN 1)
      else if ch == ',' then
        .ok (TokKind.comma, s1.bumpN 1)
      else if ch == '+' then
        .ok (TokKind.plus, s1.bumpN 1)
      else if ch == '*' then
        .ok (TokKind.star, s1.bumpN 1)
      else if ch == '/' then
        .ok (TokKind.slash, s1.bumpN 1)
      else if ch == '^' then
        .ok (TokKind.caret, s1.bumpN 1)
      else if ch == '?' then
        let next := s1.bumpN 1
        if next.startsWith2 '#'.toUInt8 '"'.toUInt8 then
          let next2 := next.bumpN 1
          let (b, next3) ← readString next2
          .ok (TokKind.bnd b, next3)
        else
          match next.peek with
          | some c =>
            if isIdentStart c then
              let (b, next2) := readBareIdent next
              .ok (TokKind.bnd b, next2)
            else
              .ok (TokKind.quest, next)
          | none => .ok (TokKind.quest, next)
      else if ch == '&' then
        .ok (TokKind.amp, s1.bumpN 1)
      else if ch == '∞' then
        .ok (TokKind.inf, s1.bumpN 1)
      else if ch == '-' then
        if s1.startsWith2 '-'.toUInt8 '>'.toUInt8 then
          .ok (TokKind.arrow, s1.bumpN 2)
        else
          .ok (TokKind.minus, s1.bumpN 1)
      else if ch == '.' then
        if s1.startsWith2 '.'.toUInt8 '.'.toUInt8 then
          .ok (TokKind.dotDot, s1.bumpN 2)
        else
          .ok (TokKind.dot, s1.bumpN 1)
      else if ch == ':' then
        if s1.startsWith3 ':'.toUInt8 ':'.toUInt8 ':'.toUInt8 then
          .ok (TokKind.colons3, s1.bumpN 3)
        else if s1.startsWith2 ':'.toUInt8 ':'.toUInt8 then
          .ok (TokKind.colons2, s1.bumpN 2)
        else
          .ok (TokKind.colon, s1.bumpN 1)
      else if ch == '<' then
        if s1.startsWith2 '<'.toUInt8 '='.toUInt8 then
          .ok (TokKind.le, s1.bumpN 2)
        else
          .ok (TokKind.lt, s1.bumpN 1)
      else if ch == '>' then
        if s1.startsWith2 '>'.toUInt8 '='.toUInt8 then
          .ok (TokKind.ge, s1.bumpN 2)
        else
          .ok (TokKind.gt, s1.bumpN 1)
      else if ch == '=' then
        if s1.startsWith2 '='.toUInt8 '='.toUInt8 then
          .ok (TokKind.eqEq, s1.bumpN 2)
        else
          .ok (TokKind.eq, s1.bumpN 1)
      else if ch == '!' then
        if s1.startsWith2 '!'.toUInt8 '='.toUInt8 then
          .ok (TokKind.ne, s1.bumpN 2)
        else
          .ok (TokKind.bang, s1.bumpN 1)
      else if ch == '~' then
        match tryLexEnum s1 with
        | some (e, next) => .ok (TokKind.enum_ e, next)
        | none => .ok (TokKind.tilde, s1.bumpN 1)
      else if ch == '|' then
        let nextChar := utf8DecodeAt s1.bytes (s1.pos + 1) |>.map Prod.fst
        if nextChar.isNone || (nextChar.any isUnicodeWs) then
          .ok (TokKind.pipe, s1.bumpN 1)
        else
          let ((n, args), next) ← lexNt s1
          .ok (TokKind.nt n args, next)
      else if ch == '$' then
        let next := s1.bumpN 1
        if next.peek == some '"' then
          let (p, next2) ← readString next
          .ok (TokKind.prim p, next2)
        else
          match next.peek with
          | some c =>
            if isPrimStart c then
              let start := next.pos
              let rec scanPrim (cur : Scanner) : Scanner :=
                match cur.peek with
                | some pc =>
                  if isPrimCont pc then
                    match cur.bump with
                    | some (_, ncur) => scanPrim ncur
                    | none => cur
                  else cur
                | none => cur
              let after := scanPrim (next.bumpN 1)
              .ok (TokKind.prim (next.sliceStr start after.pos), after)
            else
              .error (next.err "expected primitive name after '$'")
          | none => .error (next.err "expected primitive name after '$'")
      else if ch == '@' then
        let next := s1.bumpN 1
        if next.peek == some '"' then
          let (c, next2) ← readString next
          .ok (TokKind.clause c, next2)
        else
          let start := next.pos
          let rec scanClause (cur : Scanner) : Scanner :=
            match cur.peek with
            | some cc =>
              if isClauseChar cc then
                match cur.bump with
                | some (_, ncur) => scanClause ncur
                | none => cur
              else cur
            | none => cur
          let after := scanClause next
          if after.pos == start then
            .error (after.err "expected clause name after '@'")
          else
            .ok (TokKind.clause (next.sliceStr start after.pos), after)
      else if ch == '#' then
        let next := s1.bumpN 1
        if next.peek == some '"' then
          let (nm, next2) ← readString next
          .ok (TokKind.ident nm true, next2)
        else if next.startsWithLabel then
          .ok (TokKind.hashLabel, next.bumpN 5)
        else
          match next.peek with
          | some d =>
            if '0' ≤ d && d ≤ '9' then
              let (idx, after) := readDigitsNat next 0
              .ok (TokKind.hashIdx idx, after)
            else
              .error (next.err "unexpected token starting with '#'")
          | none => .error (next.err "unexpected token starting with '#'")
      else if ch == 'p' && s1.startsWith2 'p'.toUInt8 '"'.toUInt8 then
        let (p, next) ← readString (s1.bumpN 1)
        .ok (TokKind.prod p, next)
      else if ch == 't' && s1.startsWith2 't'.toUInt8 '"'.toUInt8 then
        let (t, next) ← readString (s1.bumpN 1)
        .ok (TokKind.table t, next)
      else if '0' ≤ ch && ch ≤ '9' then
        let (n, after) := readDigitsNat s1 0
        if n ≤ 0xFFFFFFFFFFFFFFFF then
          .ok (TokKind.int n.toUInt64, after)
        else
          .error (after.err "integer overflow")
      else if isIdentStart ch then
        let (nm, after) := readBareIdent s1
        .ok (TokKind.ident nm false, after)
      else
        .error (s1.err s!"unexpected character `{ch}`")
    lexAllLoop s2 headerComment' (tokens.push { kind, line, col }) false

def lex (src : String) : Except String LexOut :=
  lexAllLoop { bytes := src.toUTF8 } none #[] true

end Tools.SpecTec.Lexer

namespace Tools.SpecTec

export Lexer (KEYWORDS isKeyword isIdentStart isIdentCont isPrimStart isPrimCont isClauseChar TokKind Token LexOut lex)

end Tools.SpecTec
