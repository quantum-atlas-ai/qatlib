/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity

/-!
# A dimension bound for uniform state discrimination

[ChildsVanDamHungShparlinski2016],
[fixed preprint](https://arxiv.org/pdf/1509.09271v2), Lemma 2, Eq. (30).
The finite coordinate model takes normalized states and readout rows whose
total squared mass is one in each column. Cauchy–Schwarz bounds each
correct-label contribution by its row mass, and summing yields the
coordinate dimension divided by the number of labels.

For Eq. (30), choose orthonormal coordinates of the state span and obtain
the rows by resolving the orthogonal readout projectors. The coordinate
theorem takes this choice and the column normalization as input.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.PolynomialInt15

variable {C A S : Type*} [Fintype C] [Fintype A] [Fintype S]

/-- Average squared mass for the correct label of a uniformly chosen state. -/
noncomputable def uniformReadoutSuccess (ψ : C → S → ℂ) (row : C → A → S → ℂ) : ℝ :=
  (∑ c, ∑ a, ‖∑ j, row c a j * ψ c j‖ ^ 2) / Fintype.card C

private theorem readout_row_le (x z : S → ℂ) (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    ‖∑ j, z j * x j‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 := by
  have hnorm : ‖∑ j, z j * x j‖ ≤ ∑ j, ‖z j‖ * ‖x j‖ := by
    simpa only [norm_mul] using norm_sum_le (s := Finset.univ) (fun j => z j * x j)
  calc
    _ ≤ (∑ j, ‖z j‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ j, ‖z j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hx, mul_one]

/-- For normalized states and unit total readout mass in each column, the average
correct-label mass for a nonempty label set is at most `|S|/|C|`. -/
theorem uniform_readout_success_le_dimension [Nonempty C]
    (ψ : C → S → ℂ) (row : C → A → S → ℂ)
    (hψ : ∀ c, ∑ j, ‖ψ c j‖ ^ 2 = 1) (hrow : ∀ j, ∑ c, ∑ a, ‖row c a j‖ ^ 2 = 1) :
    uniformReadoutSuccess ψ row ≤ (Fintype.card S : ℝ) / Fintype.card C := by
  apply (div_le_div_iff_of_pos_right (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card C))).2
  calc
    (∑ c, ∑ a, ‖∑ j, row c a j * ψ c j‖ ^ 2) ≤ ∑ c, ∑ a, ∑ j, ‖row c a j‖ ^ 2 :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => readout_row_le _ _ (hψ c)
    _ = ∑ j, ∑ c, ∑ a, ‖row c a j‖ ^ 2 := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset S))]
      exact Finset.sum_comm
    _ = _ := by simp [hrow]

end Qatlib.Papers.PolynomialInt15
