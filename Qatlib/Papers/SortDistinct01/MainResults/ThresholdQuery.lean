/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SortDistinct01.MainResults.ThresholdWords
public import Qatlib.Papers.SortDistinct01.MainResults.QueryDefs

/-!
# Query support on ordered threshold inputs

[HoyerNeerbekShi2001], §3.2, Lemma 7, compares two distinct thresholds k < l.
Their phase oracles differ precisely at positions in [k,l). This gives the overlap
step from the actual query and a common isometry. The two displacements from such
a position sum to the threshold separation minus one, explaining the anti-diagonal
cutoff in Eq. (10).
-/

@[expose] public section

namespace Qatlib.Papers.SortDistinct01.MainResults

open Qatlib.Papers.SortDistinct01.MainResults (sortedInput firstOne_sortedInput)

open scoped ComplexInnerProductSpace BigOperators
open Qatlib.Papers.SortDistinct01.MainResults.QueryDefs
open Qatlib.Papers.SortDistinct01.MainResults.OrderedSearch (signOf orderedWeight)

/-- The phase of a legal ordered-search word at position i. -/
def thresholdPhase {N : ℕ} (k : Fin N) : Fin N → ℂ := signOf (sortedInput k).val

/-- For k < l, the two legal phase words differ exactly from k up to but excluding l. -/
theorem threshold_phase_diff_iff {N : ℕ} {k l : Fin N} (h : k < l) (i : Fin N) :
    thresholdPhase k i ≠ thresholdPhase l i ↔ k ≤ i ∧ i < l := by
  by_cases hk : k ≤ i
  · by_cases hl : l ≤ i
    · simp [thresholdPhase, signOf, sortedInput, hk, hl, not_lt_of_ge hl]
    · norm_num [thresholdPhase, signOf, sortedInput, hk, hl, lt_of_not_ge hl]
  · have hl : ¬ l ≤ i := fun hli => hk (h.le.trans hli)
    simp [thresholdPhase, signOf, sortedInput, hk, hl]

/-- A query followed by any common unitary has overlap change supported on the
interval between the two thresholds. -/
theorem threshold_query_overlap {N Z : ℕ} (k l : Fin N) (h : k < l)
    (u v : QState Z N) (U : QState Z N ≃ₗᵢ[ℂ] QState Z N) :
    ‖⟪u,v⟫ - ⟪U (phaseOracle (thresholdPhase k) u), U (phaseOracle (thresholdPhase l) v)⟫‖ ≤
      2 * ∑ i ∈ Finset.univ.filter (fun i => k ≤ i ∧ i < l), blockNorm u i * blockNorm v i := by
  have hsign (t i : Fin N) : thresholdPhase t i = 1 ∨ thresholdPhase t i = -1 := by
    by_cases ht : t ≤ i <;> simp [thresholdPhase, signOf, sortedInput, ht]
  simpa only [threshold_phase_diff_iff h] using
    lemma5_unitary_step_bound U (hsign k) (hsign l) u v

/-- The two (zero-based) displacements in the threshold query sum identify exactly one
Hilbert anti-diagonal and are within the finite cutoff. -/
theorem threshold_displacement_cutoff {N : ℕ} (k l i : Fin N) (hki : k ≤ i) (hil : i < l) :
    (i.val - k.val) + (l.val - i.val - 1) + 1 = l.val - k.val ∧
    (i.val - k.val) + (l.val - i.val - 1) + 1 ≤ N - 1 := by omega

/-- The complex progress change after an actual oracle call and common unitary is bounded
by the first triple sum in the proof of Lemma 7. Only k ≤ i < l contributes. -/
theorem threshold_step_interval {Z N : ℕ} (ψ : Fin N → QState Z N)
    (U : QState Z N ≃ₗᵢ[ℂ] QState Z N) :
    ‖thresholdPotential ψ - thresholdPotential (fun k => U (phaseOracle (thresholdPhase k) (ψ k)))‖ ≤
      ∑ k : Fin N, ∑ l : Fin N, if k < l then
        (2 / ((l : ℝ) - k)) * ∑ i ∈ Finset.univ.filter (fun i => k ≤ i ∧ i < l),
            blockNorm (ψ k) i * blockNorm (ψ l) i else 0 := by
  classical
  let w (k l : Fin N) := orderedWeight (sortedInput k) (sortedInput l)
  let ψ' := fun k => U (phaseOracle (thresholdPhase k) (ψ k))
  let d (k l : Fin N) := ⟪ψ k, ψ l⟫ - ⟪ψ' k, ψ' l⟫
  have he : thresholdPotential ψ - thresholdPotential ψ' =
      ∑ k : Fin N, ∑ l : Fin N, (w k l : ℂ) * d k l := by
    simp only [thresholdPotential, w, d, mul_sub, Finset.sum_sub_distrib]
  change ‖thresholdPotential ψ - thresholdPotential ψ'‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  by_cases h : k < l
  · have hw : w k l = 1 / ((l : ℝ) - k) := by simp [w, orderedWeight, firstOne_sortedInput, h]
    have hh : (0 : ℝ) < (l : ℝ) - k := sub_pos.mpr (by exact_mod_cast h)
    simp only [h, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw, abs_of_pos (by positivity)]
    calc
      _ ≤ (1 / ((l : ℝ) - k)) * _ := mul_le_mul_of_nonneg_left
        (threshold_query_overlap k l h (ψ k) (ψ l) U) (by positivity)
      _ = _ := by ring
  · simp [w, orderedWeight, firstOne_sortedInput, h]

/-- A threshold pair (k,i) carries the query position i either on the true side,
at displacement i−k, or on the false side, at displacement k−i−1. -/
def queryDisplacement {N : ℕ} (k i : Fin N) : Fin N ⊕ Fin N :=
  if k ≤ i then Sum.inl ⟨i.val - k.val, by omega⟩
  else Sum.inr ⟨k.val - i.val - 1, by omega⟩

/-- The squared norm in a displacement bin, summed over all input states at the
fixed query step. The final always-true query bit may be retained in the budget. -/
noncomputable def displacementMass {Z N : ℕ} (ψ : Fin N → QState Z N) (b : Fin N ⊕ Fin N) : ℝ :=
  ∑ p : Fin N × Fin N, if queryDisplacement p.1 p.2 = b then blockNormSq (ψ p.1) p.2 else 0

/-- Both displacement families together have squared mass N for N normalized states.
Restricting to the source's first N−1 bins on each side can only decrease this sum. -/
theorem displacement_mass_sum {Z N : ℕ} (ψ : Fin N → QState Z N) (hu : ∀ k, ‖ψ k‖ = 1) :
    (∑ b : Fin N ⊕ Fin N, displacementMass ψ b) = N := by
  classical
  unfold displacementMass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  have hrow (k : Fin N) : (∑ i, blockNormSq (ψ k) i) = 1 := by
    have h := congrArg (fun r : ℝ => r^2) (hu k)
    simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, blockNormSq, one_pow,
      Finset.sum_comm (f := fun (z : Fin Z) (i : Fin N) => ‖ψ k (z,i)‖ ^ 2)] using h
  simp [hrow]

end Qatlib.Papers.SortDistinct01.MainResults
