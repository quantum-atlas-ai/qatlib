/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLowerBound

@[expose] public section

/-!
# A joint check of the reflection total and footnote 3

Section 3.1 of arXiv:2504.01065v1 describes fresh intermediate flags
and a phase on the final flag. Read the correction term in footnote 3
as an additional charge in the same entangling-gate units as the
reported total. For separate binary flag computations, those two
figures are incompatible, even allowing joint feedback after the
phase. If runtime is charged in different units, or a compiler fuses
the forward joins, this comparison does not apply.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FootnoteCost

open Matrix
open Qatlib.Foundations.PureStateMath
open FlagObstruction FlagLayers FlagLimit FlagLowerBound BinaryReduction

variable {n : ℕ} (s : Schedule n)

/-- The actual number of two-wire layers in the forward flag computations. -/
def forward (g : Merge (n + (n-1)) → List Layer) : ℕ :=
  (s.ops.map (fun j => (g j).length)).sum

/-- Each used join has a flag-one outcome specific to its target address.
Address bits can be flipped locally before the computation. -/
def Distinguishes (g : Merge (n + (n-1)) → List Layer) : Prop :=
  ∀ j ∈ s.ops, Detects (slices (compute (g j)))

/-- The forward prefix alone consumes at least three interactions
per join, for every chronological binary pairing. -/
theorem forward_bound {g : Merge (n + (n-1)) → List Layer} (hg : Distinguishes s g) :
    3 * (n - 1) ≤ forward s g := by
  have h (js : List (Merge (n + (n-1))))
      (hsub : ∀ j ∈ js, Detects (slices (compute (g j)))) :
      3 * js.length ≤ (js.map (fun j => (g j).length)).sum := by
    induction js with
    | nil => simp
    | cons j js ih =>
      have hj := detection_cost (g j) (hsub j (by simp))
      have ht := ih (fun k hk => hsub k (List.mem_cons_of_mem _ hk))
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  simpa only [merge_count, forward] using h s.ops hg

/-- The measured ledger leaves one fewer interaction for the forward
pass than the minimum when the correction cost is charged literally. -/
theorem incompatible (hn : 2 ≤ n)
    {g : Merge (n + (n-1)) → List Layer} (hg : Distinguishes s g) :
    (GateCount.dbqiteEntanglingCount n true : ℝ) + 1 ≤
      (forward s g : ℝ) + (GateCount.classicalCorrectionCount n : ℝ) := by
  have h : (↑(3 * (n-1) : ℕ) : ℝ) ≤ (forward s g : ℝ) := Nat.cast_le.mpr (forward_bound s hg)
  rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h
  rw [GateCount.dbqite_entangling_count_midCircuit n hn, GateCount.classicalCorrectionCount]
  norm_num at h ⊢
  linarith

/-- The same obstruction for a finite distribution over complete runs.
Only positive-mass branches are constrained. The extra charge can
include collective erasure, swaps and any further interactions.
No assumption on the measurement basis or equal branch weights is used. -/
theorem average (hn : 2 ≤ n) {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (g : Ω → Merge (n + (n-1)) → List Layer)
    (hg : ∀ x, 0 < μ x → Distinguishes s (g x)) (extra : Ω → ℕ)
    (hc : (GateCount.classicalCorrectionCount n : ℝ) ≤ ∑ x, μ x * extra x) :
    (GateCount.dbqiteEntanglingCount n true : ℝ) + 1 ≤
      ∑ x, μ x * (↑(forward s (g x) + extra x : ℕ) : ℝ) := by
  let C := (GateCount.classicalCorrectionCount n : ℝ)
  let B := (GateCount.dbqiteEntanglingCount n true : ℝ) + 1
  have he (x : Ω) : μ x * (B - C) ≤ μ x * forward s (g x) := by
    rcases (hμ x).eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left
        (sub_le_iff_le_add.mpr (incompatible s hn (hg x h))) h.le
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => he x
  rw [← Finset.sum_mul, hm, one_mul] at hs
  simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  exact (sub_le_iff_le_add.mp hs).trans (add_le_add_right hc _)

end Qatlib.Papers.RiemannQITE25.MainResults.FootnoteCost
