module

public import Std.Data.HashMap

@[expose] public section

namespace Tools.Test262Runner.Plan

/-- What a worker does next. -/
inductive Next where
  /-- The test of this index. -/
  | test (idx : Nat)
  /-- Nothing yet: tests are left, but none is worth a warm-up now (`Plan.record` may change that). -/
  | wait
  /-- No test is left. -/
  | done
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One harness's tests. -/
structure Group where
  tests : Array Nat
  head : Nat := 0
  /-- The workers it may take before its backlog is measured. -/
  slots : Nat
  /-- The workers that have joined it. -/
  joined : Nat := 0
  /-- The workers in it now. -/
  members : Nat := 0
  /-- Tests measured and their milliseconds (the jobs', without a warm-up). -/
  measured : UInt64 := 0
  ms : UInt64 := 0
  /-- The latest warm-up measured: a joining worker's first test's cost over its time. -/
  warmMs : Option UInt64 := none
  deriving Repr, Inhabited

def Group.isEmpty (g : Group) : Bool :=
  g.head >= g.tests.size

def Group.remLen (g : Group) : Nat :=
  g.tests.size - g.head

/-- The group's measured backlog per worker, if it has tests, members and measurements. -/
def Group.backlogMs (g : Group) : Option UInt64 :=
  if g.isEmpty || g.members == 0 || g.measured == 0 then
    none
  else
    some (g.remLen.toUInt64 * (g.ms / g.measured) / g.members.toUInt64)

/-- A worker's place. -/
structure Seat where
  group : Option Nat := none
  /-- Its next recorded test is its first in the group (it paid the warm-up). -/
  fresh : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The work queue, grouped by harness. -/
structure Plan where
  groups : Array Group
  seats : Array Seat
  deriving Repr, Inhabited

/-- The plan for tests `0..keys.size` in the listed order, `keys[i]` test `i`'s harness, at `jobs` workers. -/
def Plan.new {K : Type} [BEq K] [Hashable K] (keys : Array K) (jobs : Nat) : Plan := Id.run do
  let jobs := max jobs 1
  let mut index : Std.HashMap K Nat := {}
  let mut tests : Array (Array Nat) := #[]
  for h : i in [0:keys.size] do
    let k := keys[i]
    let g ← match index[k]? with
      | some g => pure g
      | none =>
        let g := tests.size
        tests := tests.push #[]
        index := index.insert k g
        pure g
    tests := tests.modify g (·.push i)
  let n := max keys.size 1
  let groups := tests.map fun t =>
    let prod := t.size * jobs
    let slots := if prod == 0 then 0 else (prod + n - 1) / n
    { tests := t, head := 0, slots := slots : Group }
  return { groups, seats := Array.replicate jobs {} }

/-- Worker `w`'s next test: its group's next, else the first-listed group with a free share, else the group with the
longest measured backlog per worker if that is over its warm-up. -/
def Plan.next (p : Plan) (w : Nat) : Plan × Next := Id.run do
  let mut groups := p.groups
  let mut seats := p.seats
  if let some g := seats[w]!.group then
    let grp := groups[g]!
    if !grp.isEmpty then
      let t := grp.tests[grp.head]!
      groups := groups.set! g { grp with head := grp.head + 1 }
      return ({ groups, seats }, .test t)
    groups := groups.set! g { grp with members := grp.members - 1 }
    seats := seats.set! w { seats[w]! with group := none }

  let isOpen := fun (g : Group) => !g.isEmpty && (g.joined < g.slots || g.members == 0)
  let mut openPick : Option (Nat × Nat) := none -- (groupIdx, firstTestIdx)
  for i in [0:groups.size] do
    let g := groups[i]!
    if isOpen g then
      let first := g.tests[g.head]!
      match openPick with
      | none => openPick := some (i, first)
      | some (_, bestFirst) =>
        if first < bestFirst then
          openPick := some (i, first)

  let pick : Option Nat := match openPick with
    | some (i, _) => some i
    | none => Id.run do
      let mut best : Option (Nat × UInt64) := none -- (groupIdx, backlog)
      for i in [0:groups.size] do
        let g := groups[i]!
        if let (some backlog, some warm) := (g.backlogMs, g.warmMs) then
          if backlog > warm then
            match best with
            | none => best := some (i, backlog)
            | some (bestIdx, bestBacklog) =>
              -- Rust: max_by_key(|&(i, backlog, _)| (backlog, Reverse(i)))
              if backlog > bestBacklog || (backlog == bestBacklog && i < bestIdx) then
                best := some (i, backlog)
      return best.map (·.1)

  let some g := pick
    | let hasRemaining := groups.any (!·.isEmpty)
      return ({ groups, seats }, if hasRemaining then .wait else .done)

  let grp := groups[g]!
  let t := grp.tests[grp.head]!
  groups := groups.set! g {
    grp with
    head := grp.head + 1
    joined := grp.joined + 1
    members := grp.members + 1
  }
  seats := seats.set! w { group := some g, fresh := true }
  return ({ groups, seats }, .test t)

/-- Worker `w`'s latest test took `ms` of jobs and `costMs` in all (its server's start and warm-up included). -/
def Plan.record (p : Plan) (w : Nat) (ms costMs : UInt64) : Plan := Id.run do
  let seat := p.seats[w]!
  let some g := seat.group
    | return p
  let grp := p.groups[g]!
  let warmMs :=
    if seat.fresh then
      some (if costMs >= ms then costMs - ms else 0)
    else
      grp.warmMs
  let grp' := {
    grp with
    measured := grp.measured + 1
    ms := grp.ms + ms
    warmMs := warmMs
  }
  let groups := p.groups.set! g grp'
  let seats := p.seats.set! w { seat with fresh := false }
  return { groups, seats }

end Tools.Test262Runner.Plan
