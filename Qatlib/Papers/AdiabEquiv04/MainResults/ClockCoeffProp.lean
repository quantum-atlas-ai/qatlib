/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.FinCases
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCoeffAlphabet
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockLocalTerms

@[expose] public section

/-!
# Entrywise interpretation of the propagation stencil

The two moving clock patterns in [AharonovEtAl2007Adiabatic], Eqs.
(5) and (6), differ only at the addressed clock bit. The full
propagation matrix therefore uses one rational constant or one
scaled gate coefficient per local entry.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Check the available clock neighbors, ignoring a clamped neighbor. -/
def clockNeighbors {L : ℕ} (l : Fin L) (c : ClockBasis L) : Bool :=
  (l.val == 0 || c (clockLeft l) == 1) && (l.val == L - 1 || c (clockRight l) == 0)

/-- In the first stencil the right neighbor is the only nonclamped guard. -/
theorem clock_neighbors_first {L : ℕ} (hL : 2 ≤ L) (l : Fin L) (h0 : l.val = 0)
    (c : ClockBasis L) : clockNeighbors l c = (c (clockRight l) == 0) := by
  have hl : l.val ≠ L - 1 := by omega
  simp only [clockNeighbors, beq_iff_eq.mpr h0, beq_false_of_ne hl, Bool.true_or,
    Bool.false_or, Bool.true_and]

/-- In the last stencil the left neighbor is the only nonclamped guard. -/
theorem clock_neighbors_last {L : ℕ} (l : Fin L) (h0 : l.val ≠ 0) (hl : l.val = L - 1)
    (c : ClockBasis L) : clockNeighbors l c = (c (clockLeft l) == 1) := by
  simp only [clockNeighbors, beq_false_of_ne h0, beq_iff_eq.mpr hl, Bool.true_or,
    Bool.false_or, Bool.and_true]

/-- Both clock guards remain in an interior stencil. -/
theorem clock_neighbors_middle {L : ℕ} (l : Fin L) (h0 : l.val ≠ 0) (hl : l.val ≠ L - 1)
    (c : ClockBasis L) :
    clockNeighbors l c = (c (clockLeft l) == 1 && c (clockRight l) == 0) := by
  simp only [clockNeighbors, beq_false_of_ne h0, beq_false_of_ne hl, Bool.false_or]

/-- The live clock sector for an individual propagation matrix entry. -/
def clockPhase {L : ℕ} (l : Fin L) (c : ClockBasis L) : Option Bool :=
  ClockLocalRecord.phase (clockNeighbors l c) (c l)

/-- A recognized phase fixes the current bit and tests its two neighbors. -/
theorem phase_iff (b : Bool) (test : Bool) (v : Fin 2) :
    ClockLocalRecord.phase test v = some b ↔ test = true ∧ v = if b then 1 else 0 := by
  cases b <;> cases test <;> fin_cases v <;> decide

/-- Recognizing the first live phase agrees exactly with the source clock predicate. -/
theorem clock_phase_before {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L) :
    clockPhase l c = some false ↔ prevPattern n L hL l c := by
  rw [clockPhase, phase_iff]
  by_cases h0 : l.val = 0
  · have ht : l = ⟨0, by omega⟩ := Fin.ext h0
    have hr : clockRight l = ⟨1, by omega⟩ := Fin.ext (by
      change min (l.val + 1) (L - 1) = 1
      omega)
    unfold prevPattern
    rw [dite_eq_left h0, clock_neighbors_first hL l h0 c, hr]
    simp [ht, and_comm]
  · by_cases hl : l.val = L - 1
    · have hleft : clockLeft l = ⟨L - 2, by omega⟩ := Fin.ext (by
        change l.val - 1 = L - 2
        omega)
      have ht : l = ⟨L - 1, by omega⟩ := Fin.ext hl
      unfold prevPattern
      rw [dite_eq_right h0, dite_eq_left hl, clock_neighbors_last l h0 hl c, hleft]
      have hc : c l = c ⟨L - 1, by omega⟩ := congrArg c ht
      simp [hc]
    · have hr : clockRight l = ⟨l.val + 1, by omega⟩ := Fin.ext (by
        change min (l.val + 1) (L - 1) = l.val + 1
        omega)
      simp [prevPattern, clockNeighbors, h0, hl, hr, clockLeft, and_left_comm, and_comm]

/-- Recognizing the second live phase agrees exactly with the source clock predicate. -/
theorem clock_phase_after {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L) :
    clockPhase l c = some true ↔ nextPattern n L hL l c := by
  rw [clockPhase, phase_iff]
  by_cases h0 : l.val = 0
  · have ht : l = ⟨0, by omega⟩ := Fin.ext h0
    have hr : clockRight l = ⟨1, by omega⟩ := Fin.ext (by
      change min (l.val + 1) (L - 1) = 1
      omega)
    unfold nextPattern
    rw [dite_eq_left h0, clock_neighbors_first hL l h0 c, hr]
    simp [ht, and_comm]
  · by_cases hl : l.val = L - 1
    · have hleft : clockLeft l = ⟨L - 2, by omega⟩ := Fin.ext (by
        change l.val - 1 = L - 2
        omega)
      have ht : l = ⟨L - 1, by omega⟩ := Fin.ext hl
      unfold nextPattern
      rw [dite_eq_right h0, dite_eq_left hl, clock_neighbors_last l h0 hl c, hleft]
      have hc : c l = c ⟨L - 1, by omega⟩ := congrArg c ht
      simp [hc]
    · have hr : clockRight l = ⟨l.val + 1, by omega⟩ := Fin.ext (by
        change min (l.val + 1) (L - 1) = l.val + 1
        omega)
      simp [nextPattern, clockNeighbors, h0, hl, hr, clockLeft, and_left_comm, and_comm]

/-- Any two live phases match on the clock spectators when their untouched support matches. -/
private theorem phase_clock_agree {L : ℕ} {l : Fin L} {c d : ClockBasis L} {b e : Bool}
    (hc : clockPhase l c = some b) (hd : clockPhase l d = some e)
    (h : ∀ k ∉ propagationClockWires l, c k = d k) : ClockSpectatorsAgree l c d := by
  have hC := ((phase_iff b _ _).mp hc).1
  have hD := ((phase_iff e _ _).mp hd).1
  simp only [clockNeighbors, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC hD
  intro k hk
  by_cases hk' : k ∈ propagationClockWires l
  · simp only [propagationClockWires, Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with hzero | hleft | hright
    · exact (hk hzero).elim
    · subst k
      have hn : l.val ≠ 0 := fun he => hk (Fin.ext (by simp [clockLeft, he]))
      exact (hC.1.resolve_left hn).trans (hD.1.resolve_left hn).symm
    · subst k
      have hn : l.val ≠ L - 1 := fun he => hk (Fin.ext (by
        change min (l.val + 1) (L - 1) = l.val
        omega))
      exact (hC.2.resolve_left hn).trans (hD.2.resolve_left hn).symm
  · exact h k hk'

/-- The ordered gate bits extracted from a full computational configuration. -/
def gateCoordinates {n : ℕ} (g : TwoQubitGate n) (x : CompBasis n) : GateBits :=
  (x g.i, x g.j)

/-- At a shared live clock phase, equality of the addressed gate bits
characterizes equality of full configurations with the same spectators. -/
private theorem same_phase_eq {n L : ℕ} {l : Fin L} {g : TwoQubitGate n}
    {x y : TotalBasis n L} {b : Bool}
    (hx : clockPhase l x.2 = some b) (hy : clockPhase l y.2 = some b)
    (hs : AgreeOffWirePair {g.i, g.j} (propagationClockWires l) x y) :
    x = y ↔ gateCoordinates g x.1 = gateCoordinates g y.1 := by
  refine ⟨congrArg (fun z : TotalBasis n L => gateCoordinates g z.1), ?_⟩
  intro h
  have hclock := phase_clock_agree hx hy hs.2
  apply Prod.ext
  · funext i
    by_cases hi : i = g.i
    · exact hi ▸ congrArg Prod.fst h
    by_cases hj : i = g.j
    · exact hj ▸ congrArg Prod.snd h
    exact hs.1 i (by simp [hi, hj])
  · funext i
    by_cases hi : i = l
    · subst i
      exact ((phase_iff b _ _).mp hx).2.trans ((phase_iff b _ _).mp hy).2.symm
    · exact hclock i hi

/-- The forward source matrix reads the exact gate coefficient
precisely on the before-to-after block. -/
private theorem forward_entry {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (g : TwoQubitGate n)
    (x y : TotalBasis n L) (hs : AgreeOffWirePair {g.i, g.j} (propagationClockWires l) x y) :
    localClockPairOp l (nextPattern n L hL l) (prevPattern n L hL l) (gateMatrix g) x y =
      if clockPhase l x.2 = some true ∧ clockPhase l y.2 = some false then
        g.W (gateCoordinates g x.1) (gateCoordinates g y.1) else 0 := by
  have hp := clock_phase_before (n := n) hL l y.2
  have hq := clock_phase_after (n := n) hL l x.2
  by_cases h : clockPhase l x.2 = some true ∧ clockPhase l y.2 = some false
  · have hh := phase_clock_agree h.1 h.2 hs.2
    have hd : ∀ i : Fin n, i ≠ g.i → i ≠ g.j → x.1 i = y.1 i :=
      fun i hi hj => hs.1 i (by simp [hi, hj])
    have hv : gateMatrix g x.1 y.1 = g.W (gateCoordinates g x.1) (gateCoordinates g y.1) := by
      unfold gateMatrix
      rw [ite_eq_left hd]
      rfl
    simp [h, localClockPairOp, clockPairOp, hh, hp.mp h.2, hq.mp h.1, hv]
  · have hh : ¬ (nextPattern n L hL l x.2 ∧ prevPattern n L hL l y.2) :=
      fun e => h ⟨hq.mpr e.1, hp.mpr e.2⟩
    simp [localClockPairOp, clockPairOp, h, hh]

/-- On matching spectators, the exact source propagation term
consists of the emitted local row and column coefficient. -/
theorem source_prop_cell {Gate : Type} (table : Gate → GateBits → GateBits → ℂ) (tag : Gate)
    {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (g : TwoQubitGate n)
    (hGate : ∀ row col, g.W row col = table tag row col)
    (x y : TotalBasis n L) (hs : AgreeOffWirePair {g.i, g.j} (propagationClockWires l) x y) :
    ((1 / 2 : ℂ) • (sourceProp hL (gateMatrix g) l).mat) x y =
      (ClockLocalRecord.propCell tag (clockPhase l x.2) (clockPhase l y.2)
        (gateCoordinates g x.1) (gateCoordinates g y.1)).denote table := by
  have hs' : AgreeOffWirePair {g.i, g.j} (propagationClockWires l) y x :=
    ⟨fun i hi => (hs.1 i hi).symm, fun i hi => (hs.2 i hi).symm⟩
  have hf := forward_entry hL l g x y hs
  have hr := forward_entry hL l g y x hs'
  have hp := clock_phase_before (n := n) hL l x.2
  have hq := clock_phase_after (n := n) hL l x.2
  unfold sourceProp
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, hf, hr, basisProj, liftClock, ← hp, ← hq, hGate]
  cases hx : clockPhase l x.2 with
  | none =>
    cases hy : clockPhase l y.2 <;> simp [ClockLocalRecord.propCell, ClockCoefficient.denote]
  | some b =>
    cases hy : clockPhase l y.2 with
    | none =>
      have hne : x ≠ y := fun h => by rw [h, hy] at hx; contradiction
      cases b <;> simp [ClockLocalRecord.propCell, ClockCoefficient.denote, hne]
    | some e =>
      cases b <;> cases e
      · have hh := same_phase_eq (g := g) hx hy hs
        by_cases h : gateCoordinates g x.1 = gateCoordinates g y.1
        · simp [ClockLocalRecord.propCell, ClockCoefficient.denote, hh.mpr h]
        · have hne : x ≠ y := fun e => h (hh.mp e)
          simp [ClockLocalRecord.propCell, ClockCoefficient.denote, hne, h]
      · have hne : x ≠ y := fun h => by rw [h, hy] at hx; contradiction
        simp [ClockLocalRecord.propCell, ClockCoefficient.denote, hne]
      · have hne : x ≠ y := fun h => by rw [h, hy] at hx; contradiction
        simp [ClockLocalRecord.propCell, ClockCoefficient.denote, hne]
      · have hh := same_phase_eq (g := g) hx hy hs
        by_cases h : gateCoordinates g x.1 = gateCoordinates g y.1
        · simp [ClockLocalRecord.propCell, ClockCoefficient.denote, hh.mpr h]
        · have hne : x ≠ y := fun e => h (hh.mp e)
          simp [ClockLocalRecord.propCell, ClockCoefficient.denote, hne, h]

end Qatlib.Papers.AdiabEquiv04.MainResults
