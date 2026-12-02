module

public import Tools.SpecTec.Ast
public import Tools.SpecTec.SpecModel.Ast

@[expose] public section

/-!
# Lexer and recursive-descent parser for `spec/spectec/prose/*.spectec`
-/

namespace Tools.SpecTec.SpecModel.Parse

open Tools.SpecTec
open Tools.SpecTec.SpecModel

inductive MTokKind where
  | doc (text : String)
  | modDoc (text : String)
  | ident (name : String)
  | str (val : String)
  | char (val : Char)
  | int (val : UInt64)
  | hex (raw : String)
  | arrow
  | fatArrow
  | iff
  | bind
  | turnstile
  | le
  | ge
  | eqEq
  | ne
  | propNe
  | append
  | cons
  | assign
  | logicAnd
  | logicOr
  | boolAnd
  | boolOr
  | dotDot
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
  | percent
  | caret
  | bang
  | pipe
  | at_
  | quest
  | eof
  deriving Repr, BEq, DecidableEq, Inhabited

structure MToken where
  kind : MTokKind
  line : Nat
  col : Nat
  deriving Repr, BEq, Inhabited

@[inline] def isIdStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' ||
  ('α' ≤ c && c ≤ 'ω') || ('Α' ≤ c && c ≤ 'Ω')

@[inline] def isIdCont (c : Char) : Bool :=
  isIdStart c || ('0' ≤ c && c ≤ '9') || c == '\'' || c == '?' ||
  (0x2080 ≤ c.toNat && c.toNat ≤ 0x209C)

@[inline] def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 12

@[inline] def isHexDigit (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

structure MLexer where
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

@[inline] def MLexer.peek (l : MLexer) : Option Char :=
  (utf8DecodeAt l.bytes l.pos).map Prod.fst

@[inline] def MLexer.bump (l : MLexer) : Option (Char × MLexer) :=
  match utf8DecodeAt l.bytes l.pos with
  | none => none
  | some (ch, w) =>
    let pos' := l.pos + w
    if ch == '\n' then
      some (ch, { l with pos := pos', line := l.line + 1, col := 1 })
    else
      some (ch, { l with pos := pos', col := l.col + 1 })

@[inline] def MLexer.err (l : MLexer) (msg : String) : String :=
  s!"line {l.line}:{l.col}: {msg}"

@[inline] def MLexer.sliceStr (l : MLexer) (start stop : Nat) : String :=
  String.fromUTF8! (l.bytes.extract start stop)

@[inline] def MLexer.startsWithAscii (l : MLexer) (pat : String) : Bool :=
  let pb := pat.toUTF8
  if l.pos + pb.size > l.bytes.size then
    false
  else
    let rec check (i : Nat) : Bool :=
      if i >= pb.size then true
      else if l.bytes[l.pos + i]! == pb[i]! then check (i + 1)
      else false
    check 0

partial def skipAsciiWs (l : MLexer) : MLexer :=
  match l.peek with
  | some c =>
    if isAsciiWs c then
      match l.bump with
      | some (_, next) => skipAsciiWs next
      | none => l
    else l
  | none => l

partial def skipHorizWs (l : MLexer) : MLexer :=
  match l.peek with
  | some c =>
    if c == ' ' || c == '\t' then
      match l.bump with
      | some (_, next) => skipHorizWs next
      | none => l
    else l
  | none => l

partial def readUntilEol (l : MLexer) : MLexer :=
  match l.peek with
  | some c =>
    if c == '\n' || c == '\r' then l
    else
      match l.bump with
      | some (_, next) => readUntilEol next
      | none => l
  | none => l

def consumeEol (l : MLexer) : MLexer :=
  let l1 := if l.peek == some '\r' then match l.bump with | some (_, next) => next | none => l else l
  if l1.peek == some '\n' then match l1.bump with | some (_, next) => next | none => l1 else l1

def readLineText (l : MLexer) : String × MLexer :=
  let start := l.pos
  let after := readUntilEol l
  let s := l.sliceStr start after.pos
  let afterEol := consumeEol after
  let stripped := if s.startsWith " " then (s.drop 1).toString else s
  (stripped, afterEol)

def multiOps : Array (String × MTokKind) := #[
  ("<=>", .iff),
  ("<-", .bind),
  ("<=", .le),
  (">=", .ge),
  ("==", .eqEq),
  ("!=", .ne),
  ("<>", .propNe),
  ("++", .append),
  ("::", .cons),
  (":=", .assign),
  (":-", .turnstile),
  ("->", .arrow),
  ("=>", .fatArrow),
  ("/\\", .logicAnd),
  ("\\/", .logicOr),
  ("&&", .boolAnd),
  ("||", .boolOr),
  ("..", .dotDot)
]

def lexOpOrPunct (l : MLexer) (line col : Nat) : Option (MToken × MLexer) := Id.run do
  for (sym, kind) in multiOps do
    if l.startsWithAscii sym then
      let n := sym.utf8ByteSize
      return some ({ kind, line, col }, { l with pos := l.pos + n, col := l.col + n })
  if l.pos >= l.bytes.size then
    return none
  let single : Option MTokKind :=
    match Char.ofNat l.bytes[l.pos]!.toNat with
    | '{' => some .lBrace
    | '}' => some .rBrace
    | '(' => some .lParen
    | ')' => some .rParen
    | '[' => some .lBracket
    | ']' => some .rBracket
    | ':' => some .colon
    | ';' => some .semi
    | ',' => some .comma
    | '.' => some .dot
    | '=' => some .eq
    | '<' => some .lt
    | '>' => some .gt
    | '+' => some .plus
    | '-' => some .minus
    | '*' => some .star
    | '/' => some .slash
    | '%' => some .percent
    | '^' => some .caret
    | '!' => some .bang
    | '|' => some .pipe
    | '@' => some .at_
    | '?' => some .quest
    | _ => none
  match single with
  | none => return none
  | some k =>
    match l.bump with
    | some (_, next) => return some ({ kind := k, line, col }, next)
    | none => return none

partial def readMStr (l : MLexer) (acc : String) : Except String (String × MLexer) := do
  match l.bump with
  | some ('"', next) => .ok (acc, next)
  | some ('\\', next) =>
    match next.bump with
    | some ('n', n2) => readMStr n2 (acc.push '\n')
    | some ('r', n2) => readMStr n2 (acc.push '\r')
    | some ('t', n2) => readMStr n2 (acc.push '\t')
    | some ('\\', n2) => readMStr n2 (acc.push '\\')
    | some ('"', n2) => readMStr n2 (acc.push '"')
    | some (other, n2) => .error (n2.err s!"unknown escape \\{other}")
    | none => .error (next.err "unterminated string")
  | some (c, next) => readMStr next (acc.push c)
  | none => .error (l.err "unterminated string")

partial def lexModDocLines (l : MLexer) (acc : Array String) : String × MLexer :=
  if l.startsWithAscii "---!" then
    let l1 := { l with pos := l.pos + 4, col := l.col + 4 }
    let (txt, l2) := readLineText l1
    let l3 := skipHorizWs l2
    lexModDocLines l3 (acc.push txt)
  else
    ("\n".intercalate acc.toList, l)

partial def lexDocLines (l : MLexer) (acc : Array String) : String × MLexer :=
  if l.startsWithAscii "---" && !l.startsWithAscii "---!" then
    let l1 := { l with pos := l.pos + 3, col := l.col + 3 }
    let (txt, l2) := readLineText l1
    let l3 := skipHorizWs l2
    lexDocLines l3 (acc.push txt)
  else
    ("\n".intercalate acc.toList, l)

partial def lexHeaderCommentLines (l : MLexer) (acc : Array String) : String × MLexer :=
  if l.startsWithAscii "--" && !l.startsWithAscii "---" then
    let start := l.pos
    let after := readUntilEol l
    let lineStr := l.sliceStr start after.pos
    let afterEol := consumeEol after
    let lNext := skipHorizWs afterEol
    lexHeaderCommentLines lNext (acc.push lineStr)
  else
    ("\n".intercalate acc.toList, l)

partial def skipLineComment (l : MLexer) : MLexer :=
  match l.bump with
  | none => l
  | some ('\n', next) => next
  | some (_, next) => skipLineComment next

partial def lexAllLoop (l : MLexer) (headerComment : Option String) (tokens : Array MToken) (atFileStart : Bool)
    : Except String (Option String × Array MToken) := do
  let l1 := skipAsciiWs l
  if l1.pos >= l1.bytes.size then
    return (headerComment, tokens.push { kind := .eof, line := l1.line, col := l1.col })
  let line := l1.line
  let col := l1.col
  if l1.startsWithAscii "---!" then
    let (doc, l2) := lexModDocLines l1 #[]
    lexAllLoop l2 headerComment (tokens.push { kind := .modDoc doc, line, col }) false
  else if l1.startsWithAscii "---" then
    let (doc, l2) := lexDocLines l1 #[]
    lexAllLoop l2 headerComment (tokens.push { kind := .doc doc, line, col }) false
  else if l1.startsWithAscii "--" then
    if atFileStart then
      let (hc, l2) := lexHeaderCommentLines l1 #[]
      lexAllLoop l2 (some hc) tokens false
    else
      let l2 := skipLineComment l1
      lexAllLoop l2 headerComment tokens false
  else
    match lexOpOrPunct l1 line col with
    | some (tok, l2) =>
      lexAllLoop l2 headerComment (tokens.push tok) false
    | none =>
      let some ch := l1.peek | return (headerComment, tokens.push { kind := .eof, line, col })
      if ch == '"' then
        let lStart := match l1.bump with | some (_, next) => next | none => l1
        let (s, l2) ← readMStr lStart ""
        lexAllLoop l2 headerComment (tokens.push { kind := .str s, line, col }) false
      else if ch == '\'' then
        let lStart := match l1.bump with | some (_, next) => next | none => l1
        let (val, lAfterChar) ←
          match lStart.bump with
          | some ('\\', n1) =>
            match n1.bump with
            | some ('n', n2) => .ok ('\n', n2)
            | some ('r', n2) => .ok ('\r', n2)
            | some ('t', n2) => .ok ('\t', n2)
            | some ('\\', n2) => .ok ('\\', n2)
            | some ('\'', n2) => .ok ('\'', n2)
            | some (other, n2) => .error (n2.err s!"unknown char escape \\{other}")
            | none => .error (n1.err "unterminated char")
          | some (c, n1) => .ok (c, n1)
          | none => .error (lStart.err "unterminated char")
        match lAfterChar.bump with
        | some ('\'', l2) =>
          lexAllLoop l2 headerComment (tokens.push { kind := .char val, line, col }) false
        | some (_, l2) => .error (l2.err "expected closing `'` in char literal")
        | none => .error (lAfterChar.err "expected closing `'` in char literal")
      else if '0' ≤ ch && ch ≤ '9' then
        if l1.startsWithAscii "0x" || l1.startsWithAscii "0X" then
          let start := l1.pos
          let lHex0 := { l1 with pos := l1.pos + 2, col := l1.col + 2 }
          let rec scanHex (cur : MLexer) : MLexer :=
            match cur.peek with
            | some c =>
              if isHexDigit c then
                match cur.bump with | some (_, next) => scanHex next | none => cur
              else cur
            | none => cur
          let l2 := scanHex lHex0
          let raw := l1.sliceStr start l2.pos
          lexAllLoop l2 headerComment (tokens.push { kind := .hex raw, line, col }) false
        else
          let rec scanDec (cur : MLexer) (acc : Nat) : Nat × MLexer :=
            match cur.peek with
            | some c =>
              if '0' ≤ c && c ≤ '9' then
                match cur.bump with
                | some (_, next) => scanDec next (acc * 10 + (c.toNat - '0'.toNat))
                | none => (acc, cur)
              else (acc, cur)
            | none => (acc, cur)
          let (n, l2) := scanDec l1 0
          if n ≤ 0xFFFFFFFFFFFFFFFF then
            lexAllLoop l2 headerComment (tokens.push { kind := .int n.toUInt64, line, col }) false
          else
            .error (l2.err "invalid integer")
      else if isIdStart ch then
        let start := l1.pos
        let lId0 := match l1.bump with | some (_, next) => next | none => l1
        let rec scanId (cur : MLexer) : MLexer :=
          match cur.peek with
          | some c =>
            if isIdCont c then
              match cur.bump with | some (_, next) => scanId next | none => cur
            else cur
          | none => cur
        let l2 := scanId lId0
        let nm := l1.sliceStr start l2.pos
        lexAllLoop l2 headerComment (tokens.push { kind := .ident nm, line, col }) false
      else
        .error (l1.err s!"unexpected character `{ch}`")

def lexSpecModel (src : String) : Except String (Option String × Array MToken) :=
  lexAllLoop { bytes := src.toUTF8 } none #[] true

/-! ## Recursive-descent parser -/

structure PState where
  toks : Array MToken
  pos : Nat := 0

abbrev P (α : Type) := StateT PState (Except String) α

@[inline] def curTok : P MToken := do
  let s ← get
  return s.toks[s.pos]!

@[inline] def peek : P MTokKind := do
  return (← curTok).kind

@[inline] def peekAt (off : Nat) : P MTokKind := do
  let s ← get
  let idx := s.pos + off
  if idx < s.toks.size then
    return s.toks[idx]!.kind
  else
    return .eof

@[inline] def savePos : P Nat := do
  return (← get).pos

@[inline] def restorePos (p : Nat) : P Unit := do
  modify fun s => { s with pos := p }

def pErr (msg : String) : P α := do
  let t ← curTok
  throw s!"line {t.line}:{t.col}: {msg} (found {repr t.kind})"

@[inline] def bump : P MToken := do
  let s ← get
  let t := s.toks[s.pos]!
  if t.kind != .eof then
    set { s with pos := s.pos + 1 }
  return t

@[inline] def atKw (kw : String) : P Bool := do
  match ← peek with
  | .ident s => return s == kw
  | _ => return false

@[inline] def eatKw (kw : String) : P Bool := do
  if ← atKw kw then
    let _ ← bump
    return true
  else
    return false

def expectKw (kw : String) : P Unit := do
  if !(← eatKw kw) then
    pErr s!"expected `{kw}`"

@[inline] def eat (want : MTokKind) : P Bool := do
  if (← peek) == want then
    let _ ← bump
    return true
  else
    return false

def expect (want : MTokKind) : P Unit := do
  if !(← eat want) then
    pErr s!"expected {repr want}"

def parseIdent : P String := do
  match ← peek with
  | .ident s =>
    let _ ← bump
    return s
  | _ => pErr "expected identifier"

partial def parseQName : P String := do
  let mut s ← parseIdent
  while (← peek) == .dot do
    let _ ← bump
    let part ← parseIdent
    s := s ++ "." ++ part
  return s

def takeDoc : P (Option String) := do
  match ← peek with
  | .doc d =>
    let _ ← bump
    return some d
  | _ => return none

def isItemStart : P Bool := do
  match ← peek with
  | .ident s =>
    return s == "namespace" || s == "section" || s == "mutual" || s == "open" ||
      s == "var" || s == "syntax" || s == "relation" || s == "laws" || s == "inline" || s == "def"
  | .doc _ | .modDoc _ => return true
  | _ => return false

def peekParenHasTopColon : P Bool := do
  if (← peek) != .lParen then
    return false
  let s ← get
  let mut depth : Nat := 0
  let mut i := s.pos
  while i < s.toks.size do
    match s.toks[i]!.kind with
    | .lParen | .lBracket | .lBrace => depth := depth + 1
    | .rParen | .rBracket | .rBrace =>
      depth := depth - 1
      if depth == 0 then return false
    | .colon =>
      if depth == 1 then return true
    | .eof => return false
    | _ => pure ()
    i := i + 1
  return false

def peekBinop : P (Option (MBinOp × Nat × Bool)) := do
  match ← peek with
  | .caret => return some (.pow, 80, true)
  | .star => return some (.mul, 70, false)
  | .slash => return some (.div, 70, false)
  | .percent => return some (.mod, 70, false)
  | .cons => return some (.cons, 67, true)
  | .plus => return some (.add, 65, false)
  | .minus => return some (.sub, 65, false)
  | .append => return some (.append, 65, false)
  | .eqEq => return some (.boolEq, 50, false)
  | .ne => return some (.boolNe, 50, false)
  | .lt => return some (.lt, 50, false)
  | .le => return some (.le, 50, false)
  | .gt => return some (.gt, 50, false)
  | .ge => return some (.ge, 50, false)
  | .eq => return some (.eq, 50, false)
  | .propNe => return some (.ne, 50, false)
  | .ident "mem" => return some (.mem, 50, false)
  | .ident "notmem" => return some (.notMem, 50, false)
  | .boolAnd => return some (.boolAnd, 35, false)
  | .logicAnd => return some (.and, 35, true)
  | .ident "times" => return some (.times, 35, true)
  | .boolOr => return some (.boolOr, 30, false)
  | .logicOr => return some (.or, 30, true)
  | .ident "sum" => return some (.sum, 30, true)
  | .iff => return some (.iff, 20, false)
  | _ => return none

mutual

partial def parsePat (allowOr : Bool) : P MPat := do
  let mut lhs ← parsePatCons
  if allowOr && (← peek) == .pipe then
    let mut ps : Array MPat := #[lhs]
    while ← eat .pipe do
      ps := ps.push (← parsePatCons)
    lhs := .or ps.toList
  return lhs

partial def parsePatCons : P MPat := do
  let h ← parsePatAdd
  if ← eat .cons then
    let t ← parsePatCons
    return .cons h t
  return h

partial def parsePatAdd : P MPat := do
  let p ← parsePatAtom
  if (← peek) == .plus then
    if let .var v := p then
      if let .int n ← peekAt 1 then
        let _ ← bump
        let _ ← bump
        return .addNat v n
  return p

partial def parsePatArgs : P (List MPat) := do
  if (← peek) != .lParen then
    return []
  let _ ← bump
  let mut args : Array MPat := #[]
  while (← peek) != .rParen do
    args := args.push (← parsePat true)
    if !(← eat .comma) then
      break
  expect .rParen
  return args.toList

partial def parsePatAtom : P MPat := do
  match ← peek with
  | .ident "_" =>
    let _ ← bump
    return .wild
  | .dotDot =>
    let _ ← bump
    return .dots
  | .int n =>
    let _ ← bump
    return .lit (.int n)
  | .hex h =>
    let _ ← bump
    return .lit (.hex h)
  | .str s =>
    let _ ← bump
    return .lit (.str s)
  | .char c =>
    let _ ← bump
    return .lit (.char c)
  | .ident "true" =>
    let _ ← bump
    return .lit (.bool true)
  | .ident "false" =>
    let _ ← bump
    return .lit (.bool false)
  | .dot =>
    let _ ← bump
    let tag ← parseIdent
    let args ← parsePatArgs
    return .tag tag args
  | .lParen =>
    let _ ← bump
    if ← eat .rParen then
      return .lit .unit
    let first ← parsePat true
    if ← eat .comma then
      let mut ps : Array MPat := #[first]
      while (← peek) != .rParen do
        ps := ps.push (← parsePat true)
        if !(← eat .comma) then
          break
      expect .rParen
      return .tuple ps.toList
    else
      expect .rParen
      return first
  | .lBracket =>
    let _ ← bump
    let mut ps : Array MPat := #[]
    while (← peek) != .rBracket do
      ps := ps.push (← parsePat true)
      if !(← eat .comma) then
        break
    expect .rBracket
    return .list ps.toList
  | .ident "ctor" =>
    if (← peekAt 1) == .lParen then
      let _ ← bump
      let _ ← bump
      let mut ps : Array MPat := #[]
      while (← peek) != .rParen do
        ps := ps.push (← parsePat true)
        if !(← eat .comma) then
          break
      expect .rParen
      return .anonCtor ps.toList
    else
      parseIdentPat
  | .ident _ => parseIdentPat
  | _ => pErr "expected pattern"

partial def parseIdentPat : P MPat := do
  let first ← parseIdent
  if ← eat .at_ then
    expect .lParen
    let inner ← parsePat true
    expect .rParen
    return .as_ first inner
  let mut name := first
  let mut dotted := false
  while (← peek) == .dot do
    let _ ← bump
    let part ← parseIdent
    name := name ++ "." ++ part
    dotted := true
  if (← peek) == .lParen && !(← peekParenHasTopColon) then
    let args ← parsePatArgs
    return .ctor name args
  else if dotted then
    return .ctor name []
  else
    return .var name

end

mutual

partial def parseDeclBinders : P (List MBinder) := do
  let mut bs : Array MBinder := #[]
  repeat do
    match ← peek with
    | .lParen =>
      let _ ← bump
      let mut names : Array String := #[]
      while (← peek) != .colon && (← peek) != .rParen do
        names := names.push (← parseIdent)
      let ty ← if ← eat .colon then some <$> parseExpr else pure none
      expect .rParen
      bs := bs.push (.explicit names.toList ty)
    | .lBrace =>
      let save ← savePos
      let p1 ← peekAt 1
      let isIdent1 := match p1 with | .ident _ => true | _ => false
      if p1 == .rBrace || !isIdent1 then
        break
      let _ ← bump
      let mut names : Array String := #[]
      let mut ok := true
      while (← peek) != .colon && (← peek) != .rBrace do
        match ← peek with
        | .ident s =>
          let _ ← bump
          names := names.push s
        | _ =>
          ok := false
          break
      if !ok || names.isEmpty then
        restorePos save
        break
      let mut parseTyFailed := false
      let ty ←
        if ← eat .colon then
          try
            some <$> parseExpr
          catch _ =>
            parseTyFailed := true
            pure none
        else
          pure none
      if parseTyFailed then
        restorePos save
        break
      if !(← eat .rBrace) then
        restorePos save
        break
      bs := bs.push (.implicit names.toList ty)
    | _ => break
  return bs.toList

partial def parseArm : P MMatchArm := do
  expect .pipe
  let mut alts : Array (List MPat) := #[]
  repeat do
    let mut row : Array MPat := #[]
    repeat do
      row := row.push (← parsePat false)
      if !(← eat .comma) then
        break
    alts := alts.push row.toList
    if !(← eat .pipe) then
      break
  expect .fatArrow
  let rhs ← parseExpr
  return .mk alts.toList rhs

partial def parseExpr : P MExpr :=
  parseExprPrec 0

partial def parseExprPrec (minPrec : Nat) : P MExpr := do
  let mut lhs ← parsePrefixOrAtom
  repeat do
    if (← atKw "matches") && 50 > minPrec then
      let _ ← bump
      let pat ← parsePat false
      lhs := .matches_ lhs pat
    else if (← peek) == .arrow && 25 >= minPrec then
      let _ ← bump
      let cod ← parseExprPrec 25
      lhs := .arrow none (some lhs) cod
    else
      match ← peekBinop with
      | none => break
      | some (op, prec, right) =>
        if prec < minPrec then
          break
        let _ ← bump
        let nextMin := if right then prec else prec + 1
        let rhs ← parseExprPrec nextMin
        lhs := .binOp op lhs rhs
  return lhs

partial def parsePrefixOrAtom : P MExpr := do
  match ← peek with
  | .ident "forall" => return ← parseQuant .forall_
  | .ident "exists" => return ← parseQuant .exists_
  | .ident "fun" => return ← parseFun
  | .ident "let" => return ← parseLet
  | .ident "if" => return ← parseIf
  | .ident "match" => return ← parseMatch
  | .ident "do" => return ← parseDo
  | .ident "not" =>
    let _ ← bump
    if (← atKw "forall") || (← atKw "exists") then
      let q ← parsePrefixOrAtom
      return .unOp .propNot q
    let e ← parseExprPrec 41
    return .unOp .propNot e
  | .minus =>
    let _ ← bump
    let e ← parseExprPrec 76
    return .unOp .neg e
  | .bang =>
    let _ ← bump
    let e ← parseExprPrec 76
    return .unOp .boolNot e
  | .bind =>
    let _ ← bump
    let e ← parseExprPrec 76
    return .unOp .bind e
  | _ => pure ()

  if let some arrow ← tryParseBinderArrow then
    return arrow

  let mut e ← parseAtom
  repeat do
    match ← peek with
    | .dot =>
      let _ ← bump
      let field ←
        match ← peek with
        | .ident s => let _ ← bump; pure s
        | .int n => let _ ← bump; pure (toString n)
        | _ => pErr "expected field name or tuple index after `.`"
      e := .proj e field
    | .lParen =>
      let _ ← bump
      let mut args : Array MArg := #[]
      while (← peek) != .rParen do
        match ← peek with
        | .ident k =>
          if (← peekAt 1) == .assign then
            let _ ← bump
            let _ ← bump
            args := args.push (.named k (← parseExpr))
            if !(← eat .comma) then
              break
          else
            args := args.push (.pos (← parseExpr))
            if !(← eat .comma) then
              break
        | _ =>
          args := args.push (.pos (← parseExpr))
          if !(← eat .comma) then
            break
      expect .rParen
      e := .call e args.toList
    | .lBracket =>
      let _ ← bump
      let idx ← parseExpr
      expect .rBracket
      if ← eat .quest then
        e := .indexOpt e idx
      else
        e := .index e idx
    | _ => break
  return e

partial def tryParseBinderArrow : P (Option MExpr) := do
  let save ← savePos
  if (← peek) == .lBrace then
    let p1 ← peekAt 1
    let p2 ← peekAt 2
    let p1Ident := match p1 with | .ident _ => true | _ => false
    if p1Ident && p2 != .assign && p2 != .ident "with" then
      let _ ← bump
      let mut names : Array String := #[]
      let mut ok := true
      while (← peek) != .colon && (← peek) != .rBrace do
        match ← peek with
        | .ident s =>
          let _ ← bump
          names := names.push s
        | _ =>
          ok := false
          break
      if ok && !names.isEmpty then
        let ty ←
          if ← eat .colon then
            try some <$> parseExpr catch _ => pure none
          else
            pure none
        if (← eat .rBrace) && (← eat .arrow) then
          let cod ← parseExprPrec 25
          return some (.arrow (some (.implicit names.toList ty)) none cod)
    restorePos save
  else if (← peek) == .lParen then
    let _ ← bump
    let mut names : Array String := #[]
    repeat do
      match ← peek with
      | .ident s =>
        let _ ← bump
        names := names.push s
      | _ => break
    if !names.isEmpty && (← eat .colon) then
      let tyOpt ← try some <$> parseExpr catch _ => pure none
      if let some ty := tyOpt then
        if (← eat .rParen) && (← eat .arrow) then
          let cod ← parseExprPrec 25
          return some (.arrow (some (.explicit names.toList (some ty))) none cod)
    restorePos save
  return none

partial def parseAtom : P MExpr := do
  match ← peek with
  | .int n => let _ ← bump; return .lit (.int n)
  | .hex h => let _ ← bump; return .lit (.hex h)
  | .str s => let _ ← bump; return .lit (.str s)
  | .char c => let _ ← bump; return .lit (.char c)
  | .ident "true" => let _ ← bump; return .lit (.bool true)
  | .ident "false" => let _ ← bump; return .lit (.bool false)
  | .dot =>
    let _ ← bump
    let t ← parseIdent
    return .tag t
  | .ident "ctor" =>
    if (← peekAt 1) == .lParen then
      let _ ← bump
      let _ ← bump
      let mut xs : Array MExpr := #[]
      while (← peek) != .rParen do
        xs := xs.push (← parseExpr)
        if !(← eat .comma) then
          break
      expect .rParen
      return .anonCtor xs.toList
    else
      let _ ← bump
      return .ident "ctor"
  | .ident s =>
    let _ ← bump
    return .ident s
  | .lParen =>
    let _ ← bump
    if ← eat .rParen then
      return .lit .unit
    let first ← parseExpr
    if ← eat .colon then
      let ty ← parseExpr
      expect .rParen
      return .ascribe first ty
    if ← eat .comma then
      let mut xs : Array MExpr := #[first]
      while (← peek) != .rParen do
        xs := xs.push (← parseExpr)
        if !(← eat .comma) then
          break
      expect .rParen
      return .tuple xs.toList
    else
      expect .rParen
      return first
  | .lBracket =>
    let _ ← bump
    let mut xs : Array MExpr := #[]
    while (← peek) != .rBracket do
      xs := xs.push (← parseExpr)
      if !(← eat .comma) then
        break
    expect .rBracket
    return .list xs.toList
  | .lBrace =>
    let _ ← bump
    if ← eat .rBrace then
      return .structLit none []
    let save ← savePos
    let base ←
      try
        let b ← parseExpr
        if ← eatKw "with" then
          pure (some b)
        else
          restorePos save
          pure none
      catch _ =>
        restorePos save
        pure none
    let mut fields : Array MStructFieldInit := #[]
    while (← peek) != .rBrace do
      let fname ← parseIdent
      let val ← if ← eat .assign then some <$> parseExpr else pure none
      fields := fields.push (.mk fname val)
      if !(← eat .comma) then
        break
    expect .rBrace
    return .structLit base fields.toList
  | _ => pErr "expected expression"

partial def parseQuant (q : MQuant) : P MExpr := do
  let _ ← bump
  let mut bs : Array MBinder := #[]
  while (← peek) != .comma do
    match ← peek with
    | .lParen | .lBrace =>
      let more ← parseDeclBinders
      if more.isEmpty then
        pErr "expected quantifier binder or `,`"
      for b in more do
        bs := bs.push b
    | .ident _ =>
      let name ← parseIdent
      if ← eatKw "mem" then
        let coll ← parseExprPrec 51
        bs := bs.push (.mem name coll)
      else if ← eat .lt then
        let bound ← parseExprPrec 51
        bs := bs.push (.rel name .lt bound)
      else if ← eat .le then
        let bound ← parseExprPrec 51
        bs := bs.push (.rel name .le bound)
      else
        bs := bs.push (.bare name)
    | _ => pErr "expected quantifier binder or `,`"
  expect .comma
  let body ← parseExpr
  return .quant q bs.toList body

partial def parseFun : P MExpr := do
  let _ ← bump
  if (← peek) == .pipe then
    let mut arms : Array MMatchArm := #[]
    while (← peek) == .pipe do
      arms := arms.push (← parseArm)
    expectKw "end"
    return .funCases arms.toList
  let mut ps : Array MFunParam := #[]
  while (← peek) != .fatArrow do
    if (← peek) == .lBrace then
      let bs ← parseDeclBinders
      if bs.isEmpty then
        ps := ps.push (.pat (← parsePat true))
      else
        for b in bs do
          if let .implicit names ty := b then
            ps := ps.push (.implicit names ty)
    else if (← peek) == .lParen then
      let save ← savePos
      let _ ← bump
      let mut names : Array String := #[]
      repeat do
        match ← peek with
        | .ident s =>
          let _ ← bump
          names := names.push s
        | _ => break
      if !names.isEmpty && (← eat .colon) then
        let ty ← parseExpr
        expect .rParen
        ps := ps.push (.explicit names.toList ty)
      else
        restorePos save
        ps := ps.push (.pat (← parsePat true))
    else
      ps := ps.push (.pat (← parsePat true))
  expect .fatArrow
  let body ← parseExpr
  return .fun_ ps.toList body

partial def parseLet : P MExpr := do
  let _ ← bump
  let pat ← parsePat false
  let binders ← parseDeclBinders
  let ty ← if ← eat .colon then some <$> parseExpr else pure none
  expect .assign
  let val ← parseExpr
  expectKw "in"
  let body ← parseExpr
  return .let_ pat binders ty val body

partial def parseIf : P MExpr := do
  let _ ← bump
  let c ← parseExpr
  expectKw "then"
  let t ← parseExpr
  expectKw "else"
  let f ← parseExpr
  return .if_ c t f

partial def parseMatch : P MExpr := do
  let _ ← bump
  let mut scrs : Array MExpr := #[]
  repeat do
    scrs := scrs.push (← parseExpr)
    if !(← eat .comma) then
      break
  expectKw "with"
  let mut arms : Array MMatchArm := #[]
  while (← peek) == .pipe do
    arms := arms.push (← parseArm)
  expectKw "end"
  return .match_ scrs.toList arms.toList

partial def parseDo : P MExpr := do
  let _ ← bump
  let stmts ← parseDoBlock
  return .do_ stmts

partial def parseDoBlock : P (List MDoStmt) := do
  expect .lBrace
  let mut stmts : Array MDoStmt := #[]
  while (← peek) != .rBrace do
    stmts := stmts.push (← parseDoStmt)
  let _ ← bump
  return stmts.toList

partial def parseDoStmt : P MDoStmt := do
  if ← eatKw "let" then
    let pat ← parsePat false
    let ty ← if ← eat .colon then some <$> parseExpr else pure none
    if ← eat .bind then
      let val ← parseExpr
      expect .semi
      return .letBind pat ty val
    else
      expect .assign
      let val ← parseExpr
      expect .semi
      return .letPure pat ty val
  if ← eatKw "return" then
    let e ← parseExpr
    expect .semi
    return .ret e
  if ← eatKw "if" then
    let cond ← parseExpr
    expectKw "then"
    let thenBranch ← parseDoBlock
    let elseBranch ← if ← eatKw "else" then some <$> parseDoBlock else pure none
    expect .semi
    return .if_ cond thenBranch elseBranch
  let e ← parseExpr
  expect .semi
  return .expr e

end

partial def parseDefFieldBinders : P (List MBinder) := do
  let mut bs : Array MBinder := #[]
  repeat do
    match ← peek with
    | .lParen | .lBrace =>
      let before ← savePos
      let more ← parseDeclBinders
      if more.isEmpty then
        restorePos before
        break
      for b in more do
        bs := bs.push b
    | .ident _ =>
      bs := bs.push (.bare (← parseIdent))
    | _ => break
  return bs.toList

partial def parseSyntax (doc : Option String) : P MSyntax := do
  let name ← parseQName
  let binders ← parseDeclBinders
  let body ←
    if ← eat .eq then
      MSyntaxBody.alias <$> parseExpr
    else if ← eatKw "record" then
      expect .lBrace
      let mut fields : Array MRecordField := #[]
      while (← peek) != .rBrace do
        let fdoc ← takeDoc
        let fname ← parseIdent
        let fbs ← parseDeclBinders
        expect .colon
        let ty ← parseExpr
        let default ← if ← eat .assign then some <$> parseExpr else pure none
        expect .semi
        fields := fields.push { doc := fdoc, name := fname, binders := fbs, ty, default }
      let _ ← bump
      pure (.record fields.toList)
    else
      expect .lBrace
      let mut cases : Array MVariantCase := #[]
      while (← peek) != .rBrace do
        let cdoc ← takeDoc
        expect .pipe
        let cname ← parseIdent
        let cbs ← parseDeclBinders
        cases := cases.push { doc := cdoc, name := cname, binders := cbs }
      let _ ← bump
      pure (.variant cases.toList)
  let deriving_ ←
    if ← eatKw "deriving" then
      expect .lBracket
      let mut ds : Array String := #[]
      while (← peek) != .rBracket do
        ds := ds.push (← parseQName)
        if !(← eat .comma) then
          break
      expect .rBracket
      pure ds.toList
    else
      pure []
  let defaultInhabited ←
    if ← eatKw "inhabited" then
      let ty ← parseExpr
      expect .assign
      let val ← parseExpr
      pure (some (ty, val))
    else
      pure none
  return { doc, name, binders, body, deriving_, defaultInhabited }

def parseRelation (doc : Option String) : P MRel := do
  let name ← parseQName
  let binders ← parseDeclBinders
  expect .colon
  let sig ← parseExpr
  expect .lBrace
  let mut rules : Array MRelRule := #[]
  while (← peek) != .rBrace do
    let rdoc ← takeDoc
    expectKw "rule"
    let rname ← parseIdent
    let rbs ← parseDeclBinders
    expect .colon
    let conclusion ← parseExpr
    let mut premises : Array MExpr := #[]
    if ← eat .turnstile then
      repeat do
        premises := premises.push (← parseExpr)
        if !(← eat .comma) then
          break
    expect .semi
    rules := rules.push { doc := rdoc, name := rname, binders := rbs, conclusion, premises := premises.toList }
  let _ ← bump
  return { doc, name, binders, sig, rules := rules.toList }

def parseLaws (doc : Option String) : P MLaws := do
  let name ← parseQName
  let binders ← parseDeclBinders
  let mut extends_ : Array MExpr := #[]
  if ← eatKw "extends" then
    expect .lBracket
    while (← peek) != .rBracket do
      extends_ := extends_.push (← parseExpr)
      if !(← eat .comma) then
        break
    expect .rBracket
  expect .lBrace
  let mut laws : Array MLaw := #[]
  while (← peek) != .rBrace do
    let ldoc ← takeDoc
    expectKw "law"
    let lname ← parseIdent
    expect .colon
    let prop ← parseExpr
    expect .semi
    laws := laws.push { doc := ldoc, name := lname, prop }
  let _ ← bump
  return { doc, name, binders, extends_ := extends_.toList, laws := laws.toList }

partial def parseDef (doc : Option String) (inline : Bool) (isWhere : Bool) : P MDef := do
  let name ← parseQName
  let binders ← parseDeclBinders
  let ty ← if ← eat .colon then some <$> parseExpr else pure none
  let body ←
    if ← eat .assign then
      MDefBody.expr <$> parseExpr
    else if (← peek) == .lBrace then
      let _ ← bump
      let mut fields : Array MStructDefField := #[]
      while (← peek) != .rBrace do
        let fname ← parseIdent
        let fbs ← parseDefFieldBinders
        if ← eat .assign then
          let val ← parseExpr
          expect .semi
          fields := fields.push (.val fname fbs val)
        else
          if !fbs.isEmpty then
            pErr "unexpected binders before clause match"
          let mut arms : Array MMatchArm := #[]
          while (← peek) == .pipe do
            arms := arms.push (← parseArm)
          expectKw "end"
          expect .semi
          fields := fields.push (.clauses fname arms.toList)
      let _ ← bump
      pure (.struct_ fields.toList)
    else if (← peek) == .pipe then
      let mut arms : Array MMatchArm := #[]
      while (← peek) == .pipe do
        arms := arms.push (← parseArm)
      expectKw "end"
      pure (.clauses arms.toList)
    else
      pErr "expected `:=`, `{`, or `|` in def body"
  let whereDefs ←
    if !isWhere && (← eatKw "where") then
      expect .lBrace
      let mut wds : Array MDef := #[]
      while (← peek) != .rBrace do
        let wdoc ← takeDoc
        wds := wds.push (← parseDef wdoc false true)
      let _ ← bump
      pure wds.toList
    else
      pure []
  return .mk doc inline name binders ty body whereDefs

mutual

partial def parseBlockItems : P (List MItem) := do
  expect .lBrace
  let mut items : Array MItem := #[]
  while (← peek) != .rBrace do
    if (← peek) == .eof then
      pErr "unclosed `{`"
    items := items.push (← parseItem)
  let _ ← bump
  return items.toList

partial def parseItem : P MItem := do
  if let .modDoc d ← peek then
    let _ ← bump
    return .modDoc d
  let doc ← takeDoc
  if doc.isNone then
    if ← eatKw "namespace" then
      let name ← parseQName
      let items ← parseBlockItems
      return .namespace_ name items
    if ← eatKw "section" then
      let name ← if (← peek) == .lBrace then pure none else some <$> parseIdent
      let items ← parseBlockItems
      return .section_ name items
    if ← eatKw "mutual" then
      let items ← parseBlockItems
      return .mutual_ items
    if ← eatKw "open" then
      let mut ns : Array String := #[]
      repeat do
        match ← peek with
        | .ident _ =>
          if ← isItemStart then break
          ns := ns.push (← parseQName)
        | _ => break
      return .open_ ns.toList
    if ← eatKw "var" then
      let bs ← parseDeclBinders
      return .var_ bs
  if ← eatKw "syntax" then
    return .syntax_ (← parseSyntax doc)
  if ← eatKw "relation" then
    return .relation_ (← parseRelation doc)
  if ← eatKw "laws" then
    return .laws (← parseLaws doc)
  if ← eatKw "inline" then
    expectKw "def"
    return .def_ (← parseDef doc true false)
  if ← eatKw "def" then
    return .def_ (← parseDef doc false false)
  pErr "expected specification item"

end

def parseModule : P SpecModule := do
  expectKw "spec_module"
  let targetModule ← parseQName
  let mut imports : Array String := #[]
  while ← eatKw "import" do
    imports := imports.push (← parseQName)
  let mut items : Array MItem := #[]
  while (← peek) != .eof do
    items := items.push (← parseItem)
  return { targetModule, imports := imports.toList, items := items.toList }

partial def startsWithSpecModule (relPath : String) (src : String) : Bool :=
  if relPath.startsWith "prose/" then
    true
  else
    let bytes := src.toUTF8
    let rec findFirstLine (pos : Nat) : Bool :=
      let rec skipWs (p : Nat) : Nat :=
        if p < bytes.size then
          let b := bytes[p]!
          if b == 32 || b == 9 || b == 13 || b == 10 || b == 12 then skipWs (p + 1) else p
        else p
      let p := skipWs pos
      if p >= bytes.size then
        false
      else if p + 1 < bytes.size && bytes[p]! == '-'.toUInt8 && bytes[p + 1]! == '-'.toUInt8 then
        let rec skipToNl (q : Nat) : Nat :=
          if q < bytes.size then
            if bytes[q]! == '\n'.toUInt8 then q + 1 else skipToNl (q + 1)
          else q
        findFirstLine (skipToNl (p + 2))
      else
        let kw := "spec_module".toUTF8
        if p + kw.size > bytes.size then
          false
        else
          let rec matchKw (i : Nat) : Bool :=
            if i >= kw.size then true
            else if bytes[p + i]! == kw[i]! then matchKw (i + 1)
            else false
          if !matchKw 0 then
            false
          else
            let after := p + kw.size
            after >= bytes.size ||
              bytes[after]! == ' '.toUInt8 ||
              bytes[after]! == '\t'.toUInt8 ||
              bytes[after]! == '\r'.toUInt8 ||
              bytes[after]! == '\n'.toUInt8
    findFirstLine 0

def parseSpecFile (relPath : String) (src : String) : Except String SpecFile := do
  let (headerComment, toks) ←
    match lexSpecModel src with
    | .ok r => .ok r
    | .error e => .error s!"{relPath}: {e}"
  let m ←
    match parseModule.run' { toks, pos := 0 } with
    | .ok m => .ok m
    | .error e => .error s!"{relPath}: {e}"
  return {
    relPath
    headerComment
    grammarDecl := none
    items := [.specModule m]
  }

end Tools.SpecTec.SpecModel.Parse
