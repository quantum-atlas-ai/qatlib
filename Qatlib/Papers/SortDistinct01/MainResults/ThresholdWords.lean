/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SortDistinct01.MainResults.OrderedInitial
public import Qatlib.Papers.SortDistinct01.MainResults.OverlapBound
import Mathlib.Tactic

/-!
# Ordered-search inputs and their initial weight

[HoyerNeerbekShi2001], §3.2, Eqs. (7) and (9), restricts to the nonzero sorted
Boolean words. A threshold completely determines such a word. The weight counts
one orientation of each distinct threshold pair. Summing all weights gives the
initial progress of an algorithm having a common normalized starting state.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.SortDistinct01.MainResults

open Qatlib.Papers.SortDistinct01.MainResults.OrderedSearch
open scoped BigOperators ComplexInnerProductSpace

open Qatlib.Papers.SortDistinct01.MainResults (sortedInput firstOne_sortedInput
  orderedWeight_sortedInput threshold_weight_sum)

/-- Reindex the public triangular weight identity onto the ordered pair of finite input types. -/
private theorem ordered_threshold_weight_sum (N : ℕ) :
    (∑ k : Fin N, ∑ l : Fin N, orderedWeight (sortedInput k) (sortedInput l)) =
      N * (harmonic N : ℝ) - N := by
  simp only [orderedWeight_sortedInput]
  rw [Finset.sum_comm]
  simpa only [← Fin.sum_univ_eq_sum_range] using threshold_weight_sum N

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The complex adversary progress of Eq. (7), using one legal word per threshold and
the oriented weight of Eq. (9). -/
def thresholdPotential {N : ℕ} (ψ : Fin N → E) : ℂ :=
  ∑ k : Fin N, ∑ l : Fin N,
    (orderedWeight (sortedInput k) (sortedInput l) : ℂ) * ⟪ψ k, ψ l⟫

/-- For a common initial unit vector the threshold-indexed progress is N H_N − N. -/
theorem initial_threshold_potential (N : ℕ) (u : E) (hu : ‖u‖ = 1) :
    thresholdPotential (fun _ : Fin N => u) = (N * (harmonic N : ℝ) - N : ℝ) := by
  have hs := congrArg Complex.ofReal (ordered_threshold_weight_sum N)
  push_cast at hs ⊢
  simpa [thresholdPotential, inner_self_eq_norm_sq_to_K, hu] using hs

/-- Projective readout with error at most ε gives the endpoint progress bound in §3.2
on the legal inputs. Each correct answer projector accepts its own threshold and
rejects every other threshold with the specified error. -/
theorem final_threshold_potential_le {N : ℕ} (ψ : Fin N → E) (hu : ∀ k, ‖ψ k‖ = 1)
    (P : Fin N → E →L[ℂ] E) (hi : ∀ k x, P k (P k x) = P k x)
    (hs : ∀ k x y, ⟪P k x, y⟫ = ⟪x, P k y⟫) (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hok : ∀ k, 1 - ε ≤ ‖P k (ψ k)‖ ^ 2)
    (hwrong : ∀ k l, k ≠ l → ‖P k (ψ l)‖ ^ 2 ≤ ε) :
    ‖thresholdPotential ψ‖ ≤ (N * (harmonic N : ℝ) - N) * (2 * Real.sqrt (ε * (1 - ε))) := by
  let w (k l : Fin N) := orderedWeight (sortedInput k) (sortedInput l)
  let δ := 2 * Real.sqrt (ε * (1 - ε))
  have hwn (k l : Fin N) : 0 ≤ w k l := by
    simp only [w, orderedWeight, firstOne_sortedInput]
    split_ifs with h
    · exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast h.le))
    · exact le_rfl
  have hterm (k l : Fin N) : ‖(w k l : ℂ) * ⟪ψ k, ψ l⟫‖ ≤ w k l * δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwn k l)]
    by_cases h : k = l
    · subst l; simp [w, orderedWeight]
    · exact mul_le_mul_of_nonneg_left
        (Qatlib.Papers.SortDistinct01.MainResults.OverlapBound.lemma4_overlap_bound (P k)
          (hi k) (hs k) (ψ k) (ψ l) (hu k) (hu l) ε hε he (hok k) (hwrong k l h)) (hwn k l)
  calc ‖thresholdPotential ψ‖ ≤ ∑ k, ‖∑ l, (w k l : ℂ) * ⟪ψ k, ψ l⟫‖ :=
         norm_sum_le _ _
       _ ≤ ∑ k, ∑ l, w k l * δ := by
         apply Finset.sum_le_sum
         intro k _
         exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm k l)
       _ = _ := by simp_rw [← Finset.sum_mul]; rw [show (∑ k, ∑ l, w k l) = _ from ordered_threshold_weight_sum N]

end Qatlib.Papers.SortDistinct01.MainResults
