/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Concepts.Execution.Cost.CostModels.Profile
public import Qatlib.Concepts.Execution.Cost.CostModels.CountBridge
public import Qatlib.Concepts.Execution.Cost.CostModels.Budget

@[expose] public section

/-!
# Ledgers of wire-located gate artifacts

A compiled artifact is a finite list of located gates: each gate names the wires it touches and
carries its elementary cost as modeled data. Every resource figure of an artifact is derived
from that single list. Counts are the modeled sums over the gates, so a gate whose cost is not
modeled leaves the corresponding figure `none` for the whole artifact. Depth is the longest
chain of gates that depend on each other through a shared wire, obtained by scheduling gates
backwards from the end of the artifact. Width is the number of touched wires, which is the
figure that serial composition of the public profile algebra refuses to guess.

## Main statements

* `trailFrom_append`: the trail of an appended artifact schedules its first part over the
  trail of its second part.
* `depth_append_le`: depth is subadditive over concatenation.
* `wiresOf_reuse`: a second artifact living on the wires of the first adds no width.
* `ledgerOf_append_counts`: modeled counts add over concatenation.
* `ledgerOf_queries`: the ledger agrees with the public word profile on the query count.

## Boundary

No matrix semantics is attached here: a located gate's wires and costs are scheduling data.
Realizing gates as matrices and proving that the resulting word computes a given map is left
to the consumer.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.CostModels.Profile (CostProfile optAdd optAddAssoc emptyProfile)
open Qatlib.Concepts.CostModels.CountBridge (wordProfile)
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.GateArtifacts.Ledger

variable {W : Type*}

/-- A wire-located gate occurrence. `wires` is the set of wires the gate touches. Each cost
field is a measured count, or `none` when the gate is not decomposed into that vocabulary;
`none` never stands for a zero cost. -/
structure LocatedGate (W : Type*) where
  /-- The wires the gate touches. -/
  wires : Finset W
  /-- Number of one-qubit elementary gates, when modeled. -/
  oneQ : Option ℕ
  /-- Number of two-qubit elementary gates, when modeled. -/
  twoQ : Option ℕ
  /-- T-count, when modeled. -/
  tCount : Option ℕ

/-- A compiled artifact: located gates in execution order. -/
abbrev Artifact (W : Type*) := List (LocatedGate W)

/-- Longest remaining gate trail of each wire when the gates of `p` are still to be executed
and the current trail of wire `w` is `a w`. A gate sits one level above the longest trail among
the wires it touches; wires it does not touch keep their trail. -/
def trailFrom [DecidableEq W] : Artifact W → (W → ℕ) → W → ℕ
  | [], a => a
  | g :: p, a => fun w =>
      if w ∈ g.wires then 1 + g.wires.sup (trailFrom p a) else trailFrom p a w

/-- Longest remaining gate trail of an artifact, measured from the zero baseline. -/
def trail [DecidableEq W] (p : Artifact W) : W → ℕ := trailFrom p (fun _ => 0)

/-- The set of wires an artifact touches. -/
def wiresOf [DecidableEq W] : Artifact W → Finset W
  | [] => ∅
  | g :: p => g.wires ∪ wiresOf p

/-- The depth of an artifact: the longest gate chain in which consecutive gates share a wire. -/
def depth [DecidableEq W] (p : Artifact W) : ℕ := Finset.sup (wiresOf p) (trail p)

/-- The empty artifact leaves the baseline trail unchanged. -/
theorem trailFrom_nil [DecidableEq W] (a : W → ℕ) : trailFrom ([] : Artifact W) a = a := rfl

/-- Scheduling one gate on top of a baseline trail. -/
theorem trailFrom_cons [DecidableEq W] (g : LocatedGate W) (p : Artifact W) (a : W → ℕ) (w : W) :
    trailFrom (g :: p) a w =
      if w ∈ g.wires then 1 + g.wires.sup (trailFrom p a) else trailFrom p a w := rfl

/-- The trail of an appended artifact schedules its first part over the trail of its second. -/
theorem trailFrom_append [DecidableEq W] (p q : Artifact W) (a : W → ℕ) :
    trailFrom (p ++ q) a = trailFrom p (trailFrom q a) := by
  induction p generalizing a with
  | nil => rfl
  | cons g p ih =>
      funext w
      rw [List.cons_append, trailFrom_cons, trailFrom_cons, ih]

/-- The trail of an appended artifact at one wire. -/
theorem trail_append [DecidableEq W] (p q : Artifact W) (w : W) :
    trail (p ++ q) w = trailFrom p (trail q) w := congrFun (trailFrom_append p q (fun _ => 0)) w

/-- If a baseline trail is at most another baseline plus `k` wire by wire, then scheduling any
artifact keeps that gap. -/
theorem trailFrom_le_add [DecidableEq W] (p : Artifact W) (a b : W → ℕ) (k : ℕ)
    (h : ∀ v, a v ≤ b v + k) (w : W) : trailFrom p a w ≤ trailFrom p b w + k := by
  induction p generalizing w with
  | nil => exact h w
  | cons g p ih =>
      by_cases hw : w ∈ g.wires
      · rw [trailFrom_cons, trailFrom_cons, ite_eq_left hw, ite_eq_left hw]
        have hsup : g.wires.sup (trailFrom p a) ≤ g.wires.sup (trailFrom p b) + k :=
          Finset.sup_le_iff.mpr fun v hv => by
            have hle := Finset.le_sup (f := trailFrom p b) hv
            have hih := ih v
            omega
        omega
      · rw [trailFrom_cons, trailFrom_cons, ite_eq_right hw, ite_eq_right hw]
        exact ih w

/-- A wire an artifact never touches keeps its baseline trail. -/
theorem trailFrom_of_not_mem [DecidableEq W] (p : Artifact W) (a : W → ℕ) (w : W)
    (hw : w ∉ wiresOf p) : trailFrom p a w = a w := by
  induction p with
  | nil => rfl
  | cons g p ih =>
      have h1 : w ∉ g.wires := fun hmem => hw (Finset.mem_union_left _ hmem)
      have h2 : w ∉ wiresOf p := fun hmem => hw (Finset.mem_union_right _ hmem)
      exact (trailFrom_cons g p a w).trans (ite_eq_right h1) |>.trans (ih h2)

/-- A wire an artifact never touches has zero trail. -/
theorem trail_of_not_mem [DecidableEq W] (p : Artifact W) (w : W) (hw : w ∉ wiresOf p) :
    trail p w = 0 := trailFrom_of_not_mem p (fun _ => 0) w hw

/-- The zero baseline has zero supremum on every set of wires. -/
theorem sup_zero (s : Finset W) : s.sup (fun _ : W => (0 : ℕ)) = 0 :=
  le_antisymm (Finset.sup_le_iff.mpr fun _ _ => Nat.zero_le _) (Nat.zero_le _)

/-- Every wire has trail no longer than the depth of its artifact. -/
theorem trail_le_depth [DecidableEq W] (p : Artifact W) (w : W) : trail p w ≤ depth p := by
  by_cases hw : w ∈ wiresOf p
  · exact Finset.le_sup hw
  · rw [trail_of_not_mem p w hw]; exact Nat.zero_le _

/-- Touched wires add under concatenation. -/
theorem wiresOf_append [DecidableEq W] (p q : Artifact W) :
    wiresOf (p ++ q) = wiresOf p ∪ wiresOf q := by
  induction p with
  | nil => simp [wiresOf]
  | cons g p ih => simp only [List.cons_append, wiresOf, ih, Finset.union_assoc]

/-- A second artifact living on the wires of the first adds no width. -/
theorem wiresOf_reuse [DecidableEq W] (p q : Artifact W) (hsub : wiresOf q ⊆ wiresOf p) :
    wiresOf (p ++ q) = wiresOf p := by
  rw [wiresOf_append, Finset.union_eq_left.mpr hsub]

/-- Width is subadditive over concatenation. -/
theorem card_wiresOf_append_le [DecidableEq W] (p q : Artifact W) :
    (wiresOf (p ++ q)).card ≤ (wiresOf p).card + (wiresOf q).card := by
  rw [wiresOf_append]; exact Finset.card_union_le _ _

/-- Depth is subadditive over concatenation. -/
theorem depth_append_le [DecidableEq W] (p q : Artifact W) :
    depth (p ++ q) ≤ depth p + depth q := by
  have hmono : depth (p ++ q) ≤
      Finset.sup (wiresOf (p ++ q)) (fun w => trail p w + depth q) := by
    unfold depth
    refine Finset.sup_mono_fun fun w _ => ?_
    rw [trail_append]
    exact trailFrom_le_add p (trail q) (fun _ => 0) (depth q)
      (fun v => by simpa using trail_le_depth q v) w
  refine le_trans hmono ?_
  refine le_trans (Finset.sup_le_iff.mpr fun w _ => ?_) (le_refl _)
  by_cases hw : w ∈ wiresOf p
  · exact add_le_add (Finset.le_sup hw) (le_refl _)
  · rw [trail_of_not_mem p w hw]; omega

/-- Modeled sum of a gate cost over an artifact. -/
def gateSum (F : LocatedGate W → Option ℕ) (p : Artifact W) : Option ℕ :=
  p.foldr (fun g acc => optAdd (F g) acc) (some 0)

/-- The modeled sum over one more gate adds that gate. -/
theorem gateSum_cons (F : LocatedGate W → Option ℕ) (g : LocatedGate W) (p : Artifact W) :
    gateSum F (g :: p) = optAdd (F g) (gateSum F p) := rfl

/-- The empty artifact has zero modeled sum. -/
theorem gateSum_nil (F : LocatedGate W → Option ℕ) : gateSum F ([] : Artifact W) = some 0 := rfl

/-- Folding a modeled gate count with a baseline equals the modeled addition of the
zero-baseline fold and the baseline. -/
theorem gateSum_base (F : LocatedGate W → Option ℕ) (p : Artifact W) (base : Option ℕ) :
    p.foldr (fun g acc => optAdd (F g) acc) base = optAdd (gateSum F p) base := by
  induction p generalizing base with
  | nil =>
      cases base with
      | none => rfl
      | some k => exact congrArg some (Nat.zero_add k).symm
  | cons g p ih =>
      show optAdd (F g) (p.foldr (fun g acc => optAdd (F g) acc) base) = _
      rw [ih, gateSum_cons, optAddAssoc]

/-- The cost profile of an artifact, with every figure measured off its gate list: counts are
the modeled sums over the gates, depth is the longest gate chain, and width is the number of
touched wires. An artifact realizes its oracle by gates, so it makes no query and has no macro
gate. -/
def ledgerOf [DecidableEq W] (p : Artifact W) : CostProfile where
  queries := some 0
  macroGates := some 0
  oneQ := gateSum (fun g => g.oneQ) p
  twoQ := gateSum (fun g => g.twoQ) p
  tCount := gateSum (fun g => g.tCount) p
  depth := some (depth p)
  width := some ((wiresOf p).card)

/-- The empty artifact measures genuine zeros in every field. -/
theorem ledgerOf_nil [DecidableEq W] : ledgerOf ([] : Artifact W) = emptyProfile := rfl

/-- Modeled gate counts add over concatenation. -/
theorem gateSum_append (F : LocatedGate W → Option ℕ) (p q : Artifact W) :
    gateSum F (p ++ q) = optAdd (gateSum F p) (gateSum F q) := by
  show List.foldr (fun g acc => optAdd (F g) acc) (some 0) (p ++ q) = _
  rw [List.foldr_append]
  calc List.foldr (fun g acc => optAdd (F g) acc)
        (List.foldr (fun g acc => optAdd (F g) acc) (some 0) q) p
      = optAdd (gateSum F p) (List.foldr (fun g acc => optAdd (F g) acc) (some 0) q) :=
        gateSum_base F p _
    _ = optAdd (gateSum F p) (gateSum F q) := rfl

/-- Modeled counts add over concatenation. -/
theorem ledgerOf_append_counts [DecidableEq W] (p q : Artifact W) :
    (ledgerOf (p ++ q)).oneQ = optAdd (ledgerOf p).oneQ (ledgerOf q).oneQ ∧
      (ledgerOf (p ++ q)).twoQ = optAdd (ledgerOf p).twoQ (ledgerOf q).twoQ ∧
      (ledgerOf (p ++ q)).tCount = optAdd (ledgerOf p).tCount (ledgerOf q).tCount :=
    ⟨gateSum_append _ p q, gateSum_append _ p q, gateSum_append _ p q⟩

/-- The public circuit word obtained by realizing every gate of a list with a square matrix. -/
def toCircuit (R : Type*) {G : Type*} (mat : G → Matrix R R ℂ) (p : List G) : Circuit R :=
  p.map (fun g => Step.gate (mat g))

/-- Realizing one more gate prepends its matrix gate. -/
theorem toCircuit_cons (R : Type*) {G : Type*} (mat : G → Matrix R R ℂ) (g : G) (p : List G) :
    toCircuit R mat (g :: p) = Step.gate (mat g) :: toCircuit R mat p := rfl

/-- Realizing an appended artifact appends the two words. -/
theorem toCircuit_append (R : Type*) {G : Type*} (mat : G → Matrix R R ℂ) (p q : List G) :
    toCircuit R mat (p ++ q) = toCircuit R mat p ++ toCircuit R mat q := by
  simp [toCircuit]

/-- A realized artifact makes no oracle query. -/
theorem queryCount_toCircuit (R : Type*) {G : Type*} (mat : G → Matrix R R ℂ) (p : List G) :
    QueryCount (toCircuit R mat p) = 0 := by
  induction p with
  | nil => rfl
  | cons g p ih => rw [toCircuit_cons, queryCount_gate, ih]

/-- A realized artifact has one macro gate occurrence per located gate. -/
theorem gateCount_toCircuit (R : Type*) {G : Type*} (mat : G → Matrix R R ℂ) (p : List G) :
    GateCount (toCircuit R mat p) = p.length := by
  induction p with
  | nil => rfl
  | cons g p ih => rw [toCircuit_cons, gateCount_gate, ih, List.length_cons, Nat.add_comm]

/-- The ledger of an artifact agrees with the public word profile of its realization on the
query count. -/
theorem ledgerOf_queries [DecidableEq W] (R : Type*) {G : Type*} (cost : G → LocatedGate W)
    (mat : G → Matrix R R ℂ) (p : List G) :
    (ledgerOf (p.map cost)).queries = (wordProfile (toCircuit R mat p)).queries := by
  simp [ledgerOf, wordProfile, queryCount_toCircuit]

/-- The public word profile counts one macro gate per located gate of the realized artifact. -/
theorem wordProfile_macroGates_toCircuit (R : Type*) {G : Type*} (mat : G → Matrix R R ℂ)
    (p : List G) :
    (wordProfile (toCircuit R mat p)).macroGates = some p.length := by
  simp [wordProfile, gateCount_toCircuit]

end Qatlib.Concepts.GateArtifacts.Ledger
