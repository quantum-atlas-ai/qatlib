/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeLocal

@[expose] public section

/-!
# Exact address expansion for the penalized three-local endpoints

The printed endpoints of [AharonovEtAl2007Adiabatic], Theorem 3.15
and §3.2.1, use the same circuit and clock-step addresses as the
five-local construction. Each propagation address specifies four
smaller terms, and each illegal-clock address receives the scale J.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- An individual clock term on at most three addressed wires. -/
inductive ThreeClockTermCode (n L : ℕ) where
  | clockInit
  | input (wire : Fin n)
  | clockPenalty (edge : Fin (L - 1))
  | before (step : Fin L)
  | after (step : Fin L)
  | forward (step : Fin L) (first second : Fin n)
  | reverse (step : Fin L) (first second : Fin n)

namespace ThreeClockTermCode

/-- A constant-size expansion of a compact source endpoint address. -/
def expand {n L : ℕ} : ClockTermCode n L → List (ThreeClockTermCode n L)
  | .clockInit => [.clockInit]
  | .input i => [.input i]
  | .clockPenalty i => [.clockPenalty i]
  | .propagation l a b => [.before l, .after l, .forward l a b, .reverse l a b]

/-- The computation wires selected by one expanded address. -/
def computationWires {n L : ℕ} : ThreeClockTermCode n L → Finset (Fin n)
  | .input i => {i}
  | .forward _ i j | .reverse _ i j => {i, j}
  | _ => ∅

/-- The clock wires selected by one expanded address. -/
def clockWires {n L : ℕ} (hL : 2 ≤ L) : ThreeClockTermCode n L → Finset (Fin L)
  | .clockInit => (ClockTermCode.clockInit : ClockTermCode n L).clockWires hL
  | .input i => (ClockTermCode.input i : ClockTermCode n L).clockWires hL
  | .clockPenalty i => (ClockTermCode.clockPenalty i : ClockTermCode n L).clockWires hL
  | .before l | .after l => propagationClockWires l
  | .forward l _ _ | .reverse l _ _ => {l}

/-- Every individual address specifies at most three physical wires. -/
theorem wire_count_le_three {n L : ℕ} (hL : 2 ≤ L) (a : ThreeClockTermCode n L) :
    a.computationWires.card + (a.clockWires hL).card ≤ 3 := by
  cases a with
  | clockInit => simp [computationWires, clockWires, ClockTermCode.clockWires]
  | input i => simp [computationWires, clockWires, ClockTermCode.clockWires]
  | clockPenalty i =>
    simp only [computationWires, clockWires, ClockTermCode.clockWires, Finset.card_empty, zero_add]
    exact Finset.card_le_two.trans (by decide)
  | before l | after l =>
    simp only [computationWires, clockWires, Finset.card_empty, zero_add, propagationClockWires]
    exact Finset.card_le_three
  | forward l i j | reverse l i j =>
    simp only [computationWires, clockWires, Finset.card_singleton]
    exact Nat.add_le_add_right Finset.card_le_two 1

/-- The individual weighted matrix specified by an expanded term address. -/
def sourceMatrix {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    ThreeClockTermCode n L → Matrix (TotalBasis n L) (TotalBasis n L) ℂ
  | .clockInit => ClockTermCode.sourceMatrix hL gates (.clockInit)
  | .input i => ClockTermCode.sourceMatrix hL gates (.input i)
  | .clockPenalty i => (J : ℂ) • ClockTermCode.sourceMatrix hL gates (.clockPenalty i)
  | .before l => (1 / 2 : ℂ) • basisProj (liftClock n L (prevPattern n L hL l))
  | .after l => (1 / 2 : ℂ) • basisProj (liftClock n L (nextPattern n L hL l))
  | .forward l _ _ => (-(1 / 2) : ℂ) • sourceForwardThree (gateMatrix (gates l)) l
  | .reverse l _ _ => (-(1 / 2) : ℂ) • (sourceForwardThree (gateMatrix (gates l)) l)ᴴ

/-- The value of a compact address, before the individual terms are emitted. -/
def compactMatrix {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    ClockTermCode n L → Matrix (TotalBasis n L) (TotalBasis n L) ℂ
  | .clockInit => ClockTermCode.sourceMatrix hL gates (.clockInit)
  | .input i => ClockTermCode.sourceMatrix hL gates (.input i)
  | .clockPenalty i => (J : ℂ) • ClockTermCode.sourceMatrix hL gates (.clockPenalty i)
  | .propagation l _ _ => (1 / 2 : ℂ) • (sourcePropThree hL (gateMatrix (gates l)) l).mat

/-- The four expanded propagation terms sum to the original physical block. -/
theorem expand_sum {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ)
    (a : ClockTermCode n L) :
    ((expand a).map (sourceMatrix hL gates J)).sum = compactMatrix hL gates J a := by
  cases a <;> simp only [expand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    sourceMatrix, compactMatrix, add_zero]
  unfold sourcePropThree
  simp only [smul_sub, smul_add, neg_smul]
  abel

/-- Expanding a complete endpoint description preserves its represented sum. -/
theorem expand_sum_list {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ)
    (addresses : List (ClockTermCode n L)) :
    ((addresses.flatMap expand).map (sourceMatrix hL gates J)).sum =
      (addresses.map (compactMatrix hL gates J)).sum := by
  induction addresses with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      expand_sum hL gates J a, ih]

/-- The expanded initial address list reconstructs the actual penalized initial Hamiltonian. -/
theorem initial_compact_sum {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    ((ClockTermCode.initial n L).map (compactMatrix hL gates J)).sum = (Hinit3 n L hL J).mat := by
  simp only [ClockTermCode.initial, compactMatrix, List.map_cons, List.map_append, List.sum_cons,
    List.sum_append, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange, Function.comp_def, ClockTermCode.sourceMatrix, Hinit3, Hamiltonian.add,
    Hinput, Hclock, Jclock, Hamiltonian.realSmul, Finset.smul_sum, add_assoc]

/-- The expanded final address list reconstructs the actual penalized final Hamiltonian. -/
theorem final_compact_sum {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    ((ClockTermCode.final (sourceGateWires (L := L) gates)).map (compactMatrix hL gates J)).sum =
      (sourceFinalThree n L hL gates J).mat := by
  simp only [ClockTermCode.final, compactMatrix, List.map_append, List.sum_append,
    List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,
    Function.comp_def, ClockTermCode.sourceMatrix, sourceFinalThree, Hinput, Hclock,
    Finset.smul_sum, add_assoc, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  ext x y
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, basisProj]
  congr 1

/-- Two transition addresses agree with the actual circuit's wire indices. -/
def MatchesGate {n L : ℕ} (gates : GateSeq n) : ThreeClockTermCode n L → Prop
  | .forward l i j | .reverse l i j => i = (gates l).i ∧ j = (gates l).j
  | _ => True

/-- Every individual source term with its actual gate addresses has its exact
selected local kernel and is identity on the spectator wires. -/
theorem source_term_local {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ)
    (a : ThreeClockTermCode n L) (ha : a.MatchesGate gates) :
    ClockWireLocal a.computationWires (a.clockWires hL) (a.sourceMatrix hL gates J) := by
  cases a with
  | clockInit =>
    exact Qatlib.Papers.AdiabEquiv04.MainResults.source_term_local hL gates
      (.clockInit : ClockTermCode n L) (Or.inl (by simp [ClockTermCode.initial]))
  | input i =>
    exact Qatlib.Papers.AdiabEquiv04.MainResults.source_term_local hL gates
      (.input i : ClockTermCode n L) (Or.inl (by simp [ClockTermCode.initial]))
  | clockPenalty i =>
    have h := Qatlib.Papers.AdiabEquiv04.MainResults.source_term_local hL gates
      (.clockPenalty i : ClockTermCode n L) (Or.inl (by simp [ClockTermCode.initial]))
    exact h.scale (J : ℂ)
  | before l =>
    exact (source_three_diagonals_local (n := n) hL l).1.scale (1 / 2 : ℂ)
  | after l =>
    exact (source_three_diagonals_local (n := n) hL l).2.scale (1 / 2 : ℂ)
  | forward l i j =>
    change i = (gates l).i ∧ j = (gates l).j at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact (source_three_forward_local (gates l) l).scale (-(1 / 2) : ℂ)
  | reverse l i j =>
    change i = (gates l).i ∧ j = (gates l).j at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact (source_three_forward_local (gates l) l).adjoint.scale (-(1 / 2) : ℂ)

/-- Expanding either compiled endpoint yields only addresses with the true gate wires. -/
theorem generated_matches {n L : ℕ} (gates : GateSeq n) (a : ThreeClockTermCode n L)
    (ha : a ∈ ((ClockTermCode.initial n L ++ ClockTermCode.final (sourceGateWires gates)).flatMap expand)) :
    a.MatchesGate gates := by
  obtain ⟨x, hx, hxa⟩ := List.mem_flatMap.mp ha
  cases x with
  | clockInit | input | clockPenalty =>
    simp [expand] at hxa
    subst a
    trivial
  | propagation l i j =>
    have hxFinal : ClockTermCode.propagation l i j ∈ ClockTermCode.final (sourceGateWires gates) := by
      rcases List.mem_append.mp hx with h | h
      · simp [ClockTermCode.initial, List.mem_map] at h
      · exact h
    have hxProp : ClockTermCode.propagation l i j ∈ (List.finRange L).map
        (fun k => ClockTermCode.propagation k (sourceGateWires gates k).1 (sourceGateWires gates k).2) := by
      simp only [ClockTermCode.final, List.mem_append] at hxFinal
      rcases hxFinal with (h | h) | h
      · exact h
      · simp [List.mem_map] at h
      · simp [List.mem_map] at h
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hxProp
    cases hk
    simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at hxa
    rcases hxa with rfl | rfl | rfl | rfl <;> simp [MatchesGate, sourceGateWires]

/-- The compact addresses for both endpoints decode to sums of operators on at most
three wires, with precisely the two matrices used by the physical interpolation. -/
theorem source_three_endpoints_local_code {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    let init := (ClockTermCode.initial n L).flatMap expand
    let final := (ClockTermCode.final (sourceGateWires (L := L) gates)).flatMap expand
    let matrix := sourceMatrix hL gates J
    (init.map matrix).sum = (Hinit3 n L hL J).mat ∧
      (final.map matrix).sum = (sourceFinalThree n L hL gates J).mat ∧
      ∀ a ∈ init ++ final,
        a.computationWires.card + (a.clockWires hL).card ≤ 3 ∧
          embedClockKernel a.computationWires (a.clockWires hL)
            (localClockKernel a.computationWires (a.clockWires hL) (matrix a)) = matrix a := by
  intro init final matrix
  refine ⟨(expand_sum_list hL gates J _).trans (initial_compact_sum hL gates J),
    (expand_sum_list hL gates J _).trans (final_compact_sum hL gates J), ?_⟩
  intro a ha
  have hg := generated_matches gates a (by simpa only [List.flatMap_append] using ha)
  exact ⟨a.wire_count_le_three hL, (source_term_local hL gates J a hg).embed_kernel⟩

end ThreeClockTermCode
end Qatlib.Papers.AdiabEquiv04.MainResults
