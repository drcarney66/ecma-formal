module

public import Debugger.Machine.View
public import Engine.Run
public import Engine.GC

@[expose] public section

/-!
# The debugger's adapter to the machine: the run

`runW` is `Engine.Machine.runT` with the trace replaced by the step hook `atStep`: before each
transition it asks the session (`Debugger.Session.tick`) whether to look closer, and only then whether
to pause (`consider`), with the step entered and the depth. A sub-run (a leaf's call, a predicate
the model chooses over) is `runW` under its parent: the frames and control of the configuration
whose step started it, never its state, which the step goes on writing. So a pause anywhere sees
the whole spec stack: the configuration's frames, then its parents'. A run that ends in a stop
calls `atStop` with its parent-free view of the configuration before the stopping transition. A run
that ends in a transfer (a generator's or async body's suspension or resumption) calls `atXfer`,
which keeps its frames for the context it suspends: they live on in the state's `State.frames`, and
the JS stack (`Debugger.JSStack`) walks them as the frames of that context.

The hooks' meaning is to continue (`k c`, `k ()`), and their implementation (`implemented_by`)
consults the session in between. The implementation keeps no
reference to the configuration once it continues, so that the step still updates it in place.

The names and frame views are `Debugger.Machine.View`'s.
-/

namespace Debugger.Machine

open Ecma Ecma.Machine

/-- The step `pa` enters: its algorithm and path. -/
def enteredAt (pa : Parent) : Option (AlgId × List Nat) :=
  match pa.ctl, pa.frames with
  | .code (.site _ :: _), f :: _ => some (f.alg, f.path)
  | _, _ => none

/-- A configuration's frames and control as the debugger sees them: where the control enters a step, the
innermost frame is already at that step's path. -/
def Parent.of (c : Cfg F) : Parent :=
  match c.ctl, c.frames with
  | .code (.site p :: _), f :: fs => ⟨{ f with path := p } :: fs, c.ctl⟩
  | ctl, fs => ⟨fs, ctl⟩

/-- The frames of the parents. -/
def parentsDepth (ps : List Parent) : Nat := ps.foldl (fun n p => n + p.frames.length) 0

/-- The frames the debugger shows: not the driver's own (the algorithm that runs the program, and the job loop's
frame that holds it or the host's idle step). -/
def shown (fs : List (Frame F)) : List (Frame F) :=
  fs.filter fun f => !(Engine.Host.driverAlg f.alg || f.konts.any fun
    | .args (.idleRan ..) _ _ => true
    | _ => false)

/-- The depth of `c` under the parents `ps`: all their frames and its own. -/
def depth (ps : List Parent) (c : Cfg F) : Nat := parentsDepth ps + (shown c.frames).length

/-- The pause at `c`: its frames, then those saved for the
contexts on the stack (`saved`); `base` contexts were on the stack when the root's run started. -/
def paused (P : Prog) (ps : List Parent) (pa : Parent) (c : Cfg F)
    (base : Nat) : Paused :=
  let saved := c.s.frames.map fun (a, fs) => (Show.addr a, fun (_ : Unit) => views P [] fs (.val .absent))
  { frames := fun _ => wholeStack saved (stackAddrs c.s) (views P ps (shown pa.frames) pa.ctl), state := some c.s,
    depth := depth ps c, entered := enteredAt pa, base }

/-- `c` applies `?` to a throw completion: its escape passes a callee's on. -/
@[inline] def rethrows (c : Cfg F) : Bool :=
  match c.ctl, c.frames with
  | .val (.comp t _ _), f :: _ => match f.konts with
    | .args (.leaf .q) [] [] :: _ => t == Known.eThrow
    | _ => false
  | _, _ => false

/-- The control carries a throw completion: a value, a return or an escape of one. -/
@[inline] def carriesThrow : Ctl F → Bool
  | .val (.comp t _ _) | .ret (.comp t _ _) | .esc (.comp t _ _) => t == Known.eThrow
  | _ => false

/-- The depth a transition from `c` leaves the control at: a return's caller's, else `c`'s own. -/
@[inline] def carryDepth (ps : List Parent) (c : Cfg F) : Nat :=
  match c.ctl with
  | .ret _ => depth ps c - 1
  | _ => depth ps c

/-- Outward from a frame on the span [lo, hi) of parse `k`, to the first frame with a node of `k`
that is not a non-statement node of that span: whether its span differs (`some true`) or it is a
statement node of that span (`some false`); none if there is none. -/
def scanOuter (k lo hi : Nat) : List (Frame F) → Option Bool
  | [] => none
  | f :: fs => match f.node with
    | some (.mk k' lo' hi' _ nt _ _ _) =>
      if k' != k then scanOuter k lo hi fs
      else if lo' != lo || hi' != hi then some true
      else if names.stmtNts.contains nt then some false
      else scanOuter k lo hi fs
    | none => scanOuter k lo hi fs

/-- The node of the step `c` enters (under the parents `ps`), and whether the step is a statement
boundary: step 1 of a statement row, with no outer statement frame on its span before a frame on
another span of its parse. -/
def stepNode (ps : List Parent) (pa : Parent) : Option StepNode :=
  match pa.ctl, pa.frames with
  | .code (.site _ :: _), f :: outer => match f.node with
    | some (.mk k lo hi _ nt _ _ _) =>
      let boundary := f.path == [1] && names.stmtRows.contains (f.alg.clause, f.alg.idx) &&
        ((scanOuter k lo hi outer).orElse fun _ => ps.findSome? fun p => scanOuter k lo hi p.frames).getD true
      some { stamp := k, lo, hi, nt, boundary }
    | none => none
  | _, _ => none

/-- The nodes of the frames of `c` and of the parents `ps`, innermost first. -/
def frameNodes (ps : List Parent) (c : Cfg F) : List F.Node :=
  c.frames.filterMap (·.node) ++ ps.flatMap fun p => p.frames.filterMap (·.node)

/-- The contexts on the stack if `c` starts a run of the root (no parents, no frames) or a Job of the job loop (the
host's preparation has pushed its context), else none. -/
def rootContexts (ps : List Parent) (c : Cfg F) : Option Nat :=
  match ps, c.frames, c.ctl with
  | [], [], .invoke _ => some c.s.stack.size
  | [], [f], .invoke (.clo ..) => match f.konts with
    | [.args (.jobRan ..) [] []] => some c.s.stack.size
    | _ => none
  | [], [f], .invoke (.alg ..) => match f.konts with
    | [.args (.idleRan ..) [] []] => some c.s.stack.size
    | _ => none
  | _, _, _ => none

/-- Automatic mark-sweep GC check before a transition when `--gc` is enabled. -/
@[inline] def stepAutoGC (E : Engine.Machine.Setup) (ps : List Parent)
    (gc : Option (Array Nat × Nat)) (c : Cfg F) : Option (Array Nat × Nat) × Cfg F :=
  match gc with
  | some (roots, nextGC) =>
    if c.s.heap.live ≥ nextGC then
      let (st, c) := Engine.GC.collectCfg roots c (ps.flatMap (·.frames)) (ps.map (·.ctl))
      (some (roots, Engine.GC.nextThreshold E.maxCells st.liveAfter), c)
    else (some (roots, nextGC), c)
  | none => (none, c)

/-- The transition from `c` is a transfer: the value a suspended computation is passed is at its last operand. -/
def isXfer (c : Cfg F) : Bool :=
  match c.ctl, c.frames with
  | .val _, f :: _ => match f.konts with
    | .args (.transfer _) [_] [] :: _ => true
    | _ => false
  | _, _ => false

/-! Time-travel checkpoints and deterministic replay. -/

/-- A copy-on-write checkpoint taken right before transition `snap.transitions + 1`. -/
structure Checkpoint where
  n : Nat
  c : Cfg F
  gc : Option (Array Nat × Nat)
  snap : SessionSnap

instance : Inhabited Checkpoint :=
  ⟨{ n := 0, c := { ctl := .val .absent, frames := [], s := Engine.SpecRun.s0 }, gc := none, snap := ({} : Session).snapOf }⟩

/-- Two-tier bounded checkpoint log: logarithmically thinned `coarse` (≤ 256 entries, keeping `t = 1`)
plus a rolling `recent` ring (≤ 32 entries spaced `recentStride` transitions apart). -/
structure History where
  coarse : Array Checkpoint := #[]
  coarseStride : Nat := 512
  recent : Array Checkpoint := #[]
  recentStride : Nat := 32
  target : Option (Nat × String × Option String × List Nat) := none

instance : Nonempty History := ⟨{}⟩

initialize history : IO.Ref History ← IO.mkRef {}

/-- Clears recorded checkpoints when a new session or program run starts. -/
def resetHistory : IO Unit := history.set {}

def pushRecent (rs : Array Checkpoint) (stride : Nat) (cp : Checkpoint) : Array Checkpoint :=
  let t := cp.snap.transitions + 1
  if rs.isEmpty || t ≥ rs.back!.snap.transitions + 1 + stride then
    let rs := if rs.size ≥ 32 then rs.extract 1 rs.size else rs
    rs.push cp
  else rs

def recordCheckpoint (cp : Checkpoint) : BaseIO Unit :=
  history.modify fun h =>
    let t := cp.snap.transitions + 1
    let (coarse, stride) :=
      if h.coarse.isEmpty || t ≥ h.coarse.back!.snap.transitions + 1 + h.coarseStride then
        let c1 := h.coarse.push cp
        if c1.size > 256 then
          let thinned := (List.range c1.size).foldl (init := #[]) fun acc i =>
            if i % 2 == 0 then acc.push c1[i]! else acc
          (thinned, h.coarseStride * 2)
        else (c1, h.coarseStride)
      else (h.coarse, h.coarseStride)
    { h with coarse, coarseStride := stride, recent := pushRecent h.recent h.recentStride cp }

/-- Replaces checkpoints at or after `curT` with a fresh checkpoint (used after manual `gc`). -/
def replaceCheckpointAt (cp : Checkpoint) : BaseIO Unit :=
  let t := cp.snap.transitions + 1
  history.modify fun h =>
    let coarse := (h.coarse.filter (fun x => x.snap.transitions + 1 < t)).push cp
    let recent := (h.recent.filter (fun x => x.snap.transitions + 1 < t)).push cp
    { h with coarse, recent }

/-- Sorted, deduplicated checkpoints whose transition `snap.transitions + 1 ≤ maxT`. -/
def mergedCheckpoints (h : History) (maxT : Nat) : Array Checkpoint :=
  let valid := (h.coarse ++ h.recent).filter fun cp => cp.snap.transitions + 1 ≤ maxT
  let sorted := valid.qsort fun a b => a.snap.transitions < b.snap.transitions
  sorted.foldl (init := #[]) fun acc cp =>
    if acc.isEmpty || acc.back!.snap.transitions != cp.snap.transitions then acc.push cp else acc

/-- Pure Transition metadata used by both live `atStep` and silent replay. -/
@[inline] def transFlags (ps : List Parent) (n : Nat) (c : Cfg F) :
    Bool × Bool × Bool × (Unit → Bool × Nat × Option Nat) :=
  let isStep := match c.ctl, c.frames with
    | .code (.site _ :: _), f :: _ => !Engine.Host.driverAlg f.alg
    | _, _ => false
  let (esc, throwing) := match c.ctl with
    | .esc (.comp t _ _) => (true, t == Known.eThrow)
    | .esc _ => (true, false)
    | _ => (false, false)
  let carried := fun (_ : Unit) => (carriesThrow c.ctl, carryDepth ps c, if ps.isEmpty then some n else none)
  (isStep, esc, throwing, carried)

/-- Advances one machine step purely during silent replay. -/
@[inline] def advanceSim (E : Engine.Machine.Setup) (ps : List Parent) (n : Nat) (c : Cfg F)
    (gc : Option (Array Nat × Nat)) (sSim : Session) : Option (Nat × Cfg F × Option (Array Nat × Nat) × Session) :=
  if E.full c then none else
  let xfer := isXfer c
  match Engine.Machine.stepA E c with
  | .inl c1 =>
    let sSim := if xfer then sSim.noteXferPure else sSim
    let n1 := if xfer then n + 2 else n + 1
    let (gc1, c1) := stepAutoGC E ps gc c1
    some (n1, c1, gc1, sSim)
  | .inr _ => none

/-- Tests whether simulated transition `sSim.transitions` matches `ask`. -/
def simHit? (P : Prog) (ps : List Parent) (ask : RewindAsk) (sSim : Session) (pa : Parent) (c : Cfg F)
    (isStep : Bool) (look : Look) : Option (String × Option String × List Nat) × Session :=
  match ask with
  | .reverseContinue =>
    let (thrHit, sSim) :=
      if look == Look.throw || look == Look.rethrow then
        let v := match c.ctl with | .esc v => v | _ => .absent
        sSim.throwHitPure v (look == Look.rethrow)
      else (false, sSim)
    if thrHit then (some ("exception", some "throw", []), sSim)
    else if !isStep then (none, sSim)
    else
      let ent := enteredAt pa
      let bp := sSim.bpHit ent
      let hits := if sSim.lineAt.isEmpty then [] else sSim.lineHits ent (stepNode ps pa)
      if bp || !hits.isEmpty then (some ("breakpoint", none, hits), sSim)
      else if sSim.dbgHit ent then (some ("breakpoint", some "debugger", []), sSim)
      else (none, sSim)
  | .stepBack .instr _ _ _ _ _ => (some ("step", none, []), sSim)
  | .stepBack .step .into _ _ _ _ =>
    if isStep then (some ("step", none, []), sSim) else (none, sSim)
  | .stepBack .step .over d _ _ _ =>
    if isStep && depth ps c ≤ d then (some ("step", none, []), sSim) else (none, sSim)
  | .stepBack .step .out d _ _ _ =>
    if isStep && depth ps c < d then (some ("step", none, []), sSim) else (none, sSim)
  | .stepBack .stmt mode _ d jsHere _ =>
    if !isStep then (none, sSim)
    else
      let bnd := match stepNode ps pa with
        | some nd => nd.boundary && sSim.srcs.knows nd.stamp
        | none => false
      let effMode := if jsHere then mode else .into
      match effMode with
      | .into => if bnd then (some ("step", none, []), sSim) else (none, sSim)
      | .over =>
        if c.s.stack.size ≤ d && bnd then (some ("step", none, []), sSim) else (none, sSim)
      | .out =>
        let k := c.s.stack.size
        if k < d then
          let pTmp := paused P ps pa c sSim.rootBase
          if sSim.hasJsPos (fun _ => frameNodes ps c) pTmp.frames then (some ("step", none, []), sSim)
          else (none, sSim)
        else (none, sSim)
  | .stepTo (some wantT) _ =>
    if sSim.transitions == wantT then (some ("step", none, []), sSim) else (none, sSim)
  | .stepTo none (some wantS) =>
    if isStep && sSim.steps == wantS then (some ("step", none, []), sSim) else (none, sSim)
  | .stepTo none none => (none, sSim)

/-- Simulates forward from `loCp` up to `hiT`, returning the FIRST or LAST matching transition. -/
partial def simSegment (E : Engine.Machine.Setup) (ps : List Parent) (sBase : Session)
    (loCp : Checkpoint) (hiT : Nat) (ask : RewindAsk) (stopFirst : Bool) :
    Option (Nat × String × Option String × List Nat) :=
  let P := E.X.P
  let rec loop (n : Nat) (c : Cfg F) (gc : Option (Array Nat × Nat)) (sSim : Session)
      (last : Option (Nat × String × Option String × List Nat)) :
      Option (Nat × String × Option String × List Nat) :=
    if sSim.transitions ≥ hiT then last else
    let sSim := sSim.noteRootPure (rootContexts ps c)
    let (isStep, esc, throwing, carried) := transFlags ps n c
    let (look, sSim) := sSim.tick isStep esc throwing (rethrows c) carried c.s.parses
    let sSim := sSim.noteParsesPure c.s.parses (some c.s)
    let pa := Parent.of c
    let (hit?, sSim) := simHit? P ps ask sSim pa c isStep look
    let curHit := hit?.map fun (rsn, flt, hts) => (sSim.transitions, rsn, flt, hts)
    if stopFirst && curHit.isSome then curHit
    else
      let last := curHit <|> last
      match advanceSim E ps n c gc sSim with
      | some (n1, c1, gc1, sSim1) => loop n1 c1 gc1 sSim1 last
      | none => last
  loop loCp.n loCp.c loCp.gc { sBase.restoreSnap loCp.snap with mode := .stepIn } none

/-- Replays silently from `loCp` up to right BEFORE `targetT`, refreshing `recent` checkpoints along the way. -/
partial def replayToBefore (E : Engine.Machine.Setup) (ps : List Parent) (sBase : Session)
    (loCp : Checkpoint) (targetT : Nat) (recentStride : Nat) (recent0 : Array Checkpoint) :
    Checkpoint × Array Checkpoint :=
  let rec loop (n : Nat) (c : Cfg F) (gc : Option (Array Nat × Nat)) (sSim : Session)
      (rs : Array Checkpoint) : Checkpoint × Array Checkpoint :=
    let cp : Checkpoint := { n, c, gc, snap := sSim.snapOf }
    if sSim.transitions + 1 ≥ targetT then (cp, rs)
    else
      let rs := pushRecent rs recentStride cp
      let sSim := sSim.noteRootPure (rootContexts ps c)
      let (isStep, esc, throwing, carried) := transFlags ps n c
      let (_, sSim) := sSim.tick isStep esc throwing (rethrows c) carried c.s.parses
      let sSim := sSim.noteParsesPure c.s.parses (some c.s)
      match advanceSim E ps n c gc sSim with
      | some (n1, c1, gc1, sSim1) => loop n1 c1 gc1 sSim1 rs
      | none => (cp, rs)
  loop loCp.n loCp.c loCp.gc (sBase.restoreSnap loCp.snap) recent0

/-- Resolves a pending `RewindAsk` (`maxT` is the latest transition eligible) and prepares the jump target. -/
partial def performRewind (E : Engine.Machine.Setup) (ps : List Parent) (ask : RewindAsk) (maxT : Nat) :
    IO (Option (Nat × Cfg F × Option (Array Nat × Nat))) := do
  let h ← history.get
  let sBase ← session.get
  if h.coarse.isEmpty then
    session.modify ({ · with pendingRewind := none })
    return none
  let boundT := max 1 maxT
  let allCps := mergedCheckpoints h boundT
  if allCps.isEmpty then
    session.modify ({ · with pendingRewind := none })
    return none
  let cp0 := allCps[0]!
  let firstStepT := match simSegment E ps sBase cp0 boundT (.stepTo none (some 1)) true with
    | some (t, _, _, _) => t
    | none => 1
  let entryFallback : Checkpoint × Nat × String × Option String × List Nat :=
    (cp0, firstStepT, "entry", none, [])
  let rec scanBack (idx : Nat) : Checkpoint × Nat × String × Option String × List Nat :=
    let loCp := allCps[idx]!
    let hiT := if idx + 1 < allCps.size then allCps[idx + 1]!.snap.transitions else maxT
    match simSegment E ps sBase loCp hiT ask false with
    | some (t, rsn, flt, hts) => (loCp, t, rsn, flt, hts)
    | none => if idx == 0 then entryFallback else scanBack (idx - 1)
  let chosen : Checkpoint × Nat × String × Option String × List Nat :=
    if maxT == 0 then entryFallback
    else match ask with
    | .stepBack .instr _ _ _ _ _ =>
      let t := max 1 maxT
      let cp := (allCps.filter (fun x => x.snap.transitions + 1 ≤ t)).back?.getD cp0
      (cp, t, if t ≤ firstStepT then "entry" else "step", none, [])
    | .stepTo (some wantT) _ =>
      let t := max 1 (min wantT maxT)
      let cp := (allCps.filter (fun x => x.snap.transitions + 1 ≤ t)).back?.getD cp0
      (cp, t, "step", none, [])
    | .stepBack .step .into _ _ _ curIsStep =>
      let wantS := if curIsStep then sBase.steps - 1 else sBase.steps
      if wantS ≤ 1 then entryFallback
      else
        let cp := (allCps.filter (fun x => x.snap.steps < wantS)).back?.getD cp0
        match simSegment E ps sBase cp maxT (.stepTo none (some wantS)) true with
        | some (t, rsn, flt, hts) => (cp, t, rsn, flt, hts)
        | none => entryFallback
    | .stepTo none (some wantS) =>
      if wantS ≤ 1 then entryFallback
      else
        let cp := (allCps.filter (fun x => x.snap.steps < wantS)).back?.getD cp0
        match simSegment E ps sBase cp maxT (.stepTo none (some wantS)) true with
        | some (t, rsn, flt, hts) => (cp, t, rsn, flt, hts)
        | none => entryFallback
    | .reverseContinue =>
      if sBase.throwFilter then
        -- `throwHitPure` deduplicates rethrows against `lastThrow` forward from program start
        let cp0 := allCps[0]!
        match simSegment E ps { sBase with lastThrow := none } cp0 maxT ask false with
        | some (t, rsn, flt, hts) =>
          let cp := (allCps.filter (fun x => x.snap.transitions + 1 ≤ t)).back?.getD cp0
          (cp, t, rsn, flt, hts)
        | none => entryFallback
      else
        scanBack (allCps.size - 1)
    | _ =>
      scanBack (allCps.size - 1)
  let (loCp, targetT, rsn, flt, hts) := chosen
  let recentKept := h.recent.filter fun x => x.snap.transitions + 1 ≤ loCp.snap.transitions
  let (targetCp, recent') := replayToBefore E ps sBase loCp targetT h.recentStride recentKept
  let coarse' := h.coarse.filter fun x => x.snap.transitions + 1 < targetT
  history.set { h with coarse := coarse', recent := recent', target := some (targetT, rsn, flt, hts) }
  session.modify (·.restoreSnap targetCp.snap)
  Engine.Machine.stopFrames.set none
  return some (targetCp.n, targetCp.c, targetCp.gc)

/-- What `atStep` asks `runW` to do next: advance from `c`, or jump to a rewound configuration. -/
inductive StepNext where
  | cont (c : Cfg F)
  | jump (n : Nat) (c : Cfg F) (gc : Option (Array Nat × Nat))

/-! The hooks. -/

unsafe def atStep.impl (E : Engine.Machine.Setup) (ps : List Parent) (pa : Parent) (n : Nat) (c : Cfg F)
    (gc : Option (Array Nat × Nat)) : StepNext :=
  unsafeBaseIO do
    let P := E.X.P
    -- Handle a rewind requested from `.ended` upon re-entering `runW`
    if let some (ask, true) := (← session.get).pendingRewind then
      let endT := (← session.get).transitions
      if let some (n', c', gc') ← (performRewind E ps ask endT).catchExceptions (fun _ => pure none) then
        return .jump n' c' gc'
    let sPre ← session.get
    if sPre.live && ps.isEmpty then
      recordCheckpoint { n, c, gc, snap := sPre.snapOf }
    noteRoot (rootContexts ps c)
    let sPreTick ← session.get
    let (isStep, esc, throwing, carried) := transFlags ps n c
    let look ← session.modifyGet (·.tick isStep esc throwing (rethrows c) carried c.s.parses)
    let tgt? ← history.modifyGet fun h =>
      match h.target with
      | some tgt@(t, _, _, _) =>
        if t == sPreTick.transitions + 1 then (some tgt, { h with target := none }) else (none, h)
      | none => (none, h)
    if tgt?.isSome || look != Look.no then
      let ss ← session.get
      let cfgRef ← IO.mkRef (none : Option (Cfg F))
      let collect : Array Nat → IO (GCStats × State F × List FrameView) := fun extraRoots => do
        let cur0 := (← cfgRef.swap none).getD c
        let (st, cur1) := Engine.GC.collectCfg extraRoots cur0 (ps.flatMap (·.frames)) (ps.map (·.ctl))
        cfgRef.set (some cur1)
        if sPreTick.live && ps.isEmpty then
          replaceCheckpointAt { n, c := cur1, gc, snap := sPreTick.snapOf }
        let paCur := Parent.of cur1
        let p1 := paused P ps paCur cur1 ss.rootBase
        let stats : GCStats := {
          liveBefore := st.liveBefore
          liveAfter := st.liveAfter
          collected := st.collected
          heapSize := st.totalAllocated
        }
        return (stats, cur1.s, p1.frames ())
      let p := fun (_ : Unit) => { paused P ps pa c ss.rootBase with collect := some collect }
      match tgt? with
      | some (_, rsn, flt, hts) =>
        (do
          noteParses c.s.parses (some c.s)
          if !(← session.get).tables.contains 0 then noteTable (some c.s)
          pauseAt rsn (p ()) flt hts (rewound := true)).catchExceptions fun _ => pure ()
      | none =>
        if look == Look.consider then
          (consider (enteredAt pa) (fun _ => depth ps c) (fun _ => stepNode ps pa) (fun _ => c.s.stack.size) (fun _ => frameNodes ps c)
            c.s.parses p).catchExceptions fun _ => pure ()
        else
          let v := match c.ctl with
            | .esc v => v
            | _ => .absent
          (onThrow v (look == Look.rethrow) p).catchExceptions fun _ => pure ()
      if let some (ask, fromStop) := (← session.get).pendingRewind then
        let curT := (← session.get).transitions
        let maxT := if fromStop then curT else curT - 1
        if let some (n', c', gc') ← (performRewind E ps ask maxT).catchExceptions (fun _ => pure none) then
          return .jump n' c' gc'
      let c := (← cfgRef.swap none).getD c
      return .cont c
    return .cont c

/-- Before the transition from `c` (under the parents `ps`, `n` transitions left): continues `c` or
jumps to a rewound configuration. -/
@[implemented_by atStep.impl]
def atStep (_E : Engine.Machine.Setup) (_ps : List Parent) (_pa : Parent) (_n : Nat) (c : Cfg F)
    (_gc : Option (Array Nat × Nat)) : StepNext := .cont c

unsafe def atStop.impl (E : Engine.Machine.Setup) (ps : List Parent) (pa : Parent) (r : Stop) :
    Option (Nat × Cfg F × Option (Array Nat × Nat)) :=
  unsafeBaseIO do
    let P := E.X.P
    let p : Unit → Paused := fun _ =>
      let d := parentsDepth ps + (shown pa.frames).length
      { frames := fun _ => views P ps (shown pa.frames) pa.ctl, state := none, depth := d, entered := none, stop? := some (Engine.SpecRun.stopName r) }
    (onStop p).catchExceptions fun _ => pure ()
    if let some (ask, _) := (← session.get).pendingRewind then
      let curT := (← session.get).transitions
      return ← (performRewind E ps ask curT).catchExceptions (fun _ => pure none)
    return none

/-- A run (under the parents `ps`) stopped by `r` in the transition from `pa`: consults the session,
returning `some` jump target if the user stepped back out of the stop. -/
@[implemented_by atStop.impl]
def atStop (_E : Engine.Machine.Setup) (_ps : List Parent) (_pa : Parent) (_r : Stop) :
    Option (Nat × Cfg F × Option (Array Nat × Nat)) := none

unsafe def atXfer.impl (o : Out F) : Out F := unsafeBaseIO do
  noteXfer
  return o

/-- `o`, the result of a transfer's transition, the session told. -/
@[implemented_by atXfer.impl]
def atXfer (o : Out F) : Out F := o

unsafe def noteW.impl (pa : Parent) (o : Out F) : Out F :=
  match o with
  | .inr (.stop _) | .inr (.todo _) => unsafeBaseIO do
    Engine.Machine.stopFrames.modify fun r => some (r.getD #[] ++ (pa.frames.map fun f => (f.alg, f.path)).toArray)
    return o
  | _ => unsafeBaseIO do
    if (← Engine.Machine.stopFrames.get).isSome then Engine.Machine.stopFrames.set none
    return o

/-- `o`, the result of the transition from `pa`'s configuration: `Machine.noteOut` from the frames
kept, so that a stop's site is recorded as `ecma-run` records it. -/
@[implemented_by noteW.impl]
def noteW (_pa : Parent) (o : Out F) : Out F := o

/-- A run under the parents `ps`, `n` numbering its transitions (a transfer skips a number, so that the session
sees the resumed context's transitions as another computation's): each transition through `atStep`, a stop through `atStop`, a transfer through
`atXfer`. With `sites`, a stop's frames are kept. -/
partial def runW (E : Engine.Machine.Setup) (sites : Bool) (ps : List Parent) (n : Nat) (c : Cfg F)
    (gc : Option (Array Nat × Nat) := none) : Final F :=
  let (gc, c) := stepAutoGC E ps gc c
  if E.full c then
    let pa := Parent.of c
    match atStop E ps pa .implLimit with
    | some (n', c', gc') => runW E sites ps n' c' gc'
    | none => .stop .implLimit
  else
  let pa := Parent.of c
  match atStep E ps pa n c gc with
  | .jump n' c' gc' => runW E sites ps n' c' gc'
  | .cont c =>
    let xfer := isXfer c
    let o := Engine.Machine.stepA E c
    let o := if xfer then atXfer o else o
    let o := if sites then noteW pa o else o
    match o with
    | .inl c => runW E sites ps (if xfer then n + 2 else n + 1) c gc
    | .inr (.stop r) =>
      match atStop E ps pa r with
      | some (n', c', gc') => runW E sites ps n' c' gc'
      | none => .stop r
    | .inr f => f

/-- `Engine.Machine.dispatch` over `runW`: every entry a watched run. -/
def dispatchW (E : Engine.Machine.Setup) (sites : Bool) (gcRoots : Option (Array Nat) := none) : Engine.Host.Runner :=
  let gc := gcRoots.map (·, Engine.GC.initThreshold E.maxCells)
  Engine.Machine.dispatchBy E (runW E sites [] 0 · gc)

end Debugger.Machine
