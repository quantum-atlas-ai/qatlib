/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Combinatorics.Enumerative.Composition

@[expose] public section

/-!
# Ordered-composition bound for logarithm coefficients

[RandDepth24], Appendix B, Lemma 10, groups terms of the formal
logarithm by the ordered positive compositions of the degree. Counting
these compositions directly gives a geometric majorant for the sum of
their norms. This also applies to the noncommutative coefficients of
the repeated qDRIFT channel.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.RandDepth24.MainResults

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]

/-- One term in the formal coefficient of the logarithm, in the order
in which the coefficient factors are multiplied. -/
noncomputable def logComposition (B : ℕ → A) {k : ℕ} (c : Composition k) : A :=
  (((-1 : ℝ) ^ (c.length + 1)) / c.length) • (c.blocks.map B).prod

/-- The finite degree-`k` coefficient of `log (1 + B)` for a series
whose nonconstant coefficients are given by `B`. -/
noncomputable def logCoefficient (B : ℕ → A) (k : ℕ) : A :=
  ∑ c : Composition k, logComposition B c

omit [NormedAlgebra ℝ A] in
/-- Multiplying an ordered list of series coefficients preserves
the geometric bound at the sum of the corresponding degrees. -/
private theorem norm_coeff_prod (B : ℕ → A) (r : ℝ)
    (hB : ∀ i, 0 < i → ‖B i‖ ≤ r ^ i) (lengths : List ℕ)
    (hpos : ∀ i ∈ lengths, 0 < i) :
    ‖(lengths.map B).prod‖ ≤ r ^ lengths.sum := by
  induction lengths with
  | nil => simp
  | cons i rest ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (hB i (hpos i List.mem_cons_self))
      (ih (fun j hj => hpos j (List.mem_cons_of_mem _ hj))) (norm_nonneg _)
      ((norm_nonneg _).trans (hB i (hpos i List.mem_cons_self))))

/-- The geometric coefficient bound uses the exact number of ordered
compositions instead of an integral estimate of their weights. -/
theorem log_coefficient_le (B : ℕ → A) (r : ℝ)
    (hB : ∀ i, 0 < i → ‖B i‖ ≤ r ^ i) (k : ℕ) :
    ‖logCoefficient B k‖ ≤ 2 ^ (k - 1) * r ^ k := by
  have hc (c : Composition k) : ‖logComposition B c‖ ≤ r ^ k := by
    have hp := norm_coeff_prod B r hB c.blocks (fun _ hi => c.blocks_pos hi)
    rw [c.blocks_sum] at hp
    have hscalar : ‖((-1 : ℝ) ^ (c.length + 1)) / c.length‖ ≤ 1 := by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
      by_cases hz : c.length = 0
      · simp [hz]
      · exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz) (by positivity)
    rw [logComposition, norm_smul]
    exact (mul_le_mul hscalar hp (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc
    ‖logCoefficient B k‖ ≤ ∑ c : Composition k, ‖logComposition B c‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _c : Composition k, r ^ k := Finset.sum_le_sum fun c _ => hc c
    _ = 2 ^ (k - 1) * r ^ k := by simp [composition_card, nsmul_eq_mul]

/-- In particular, coefficient input scale `2 * a` gives logarithm
coefficient scale `4 * a` as in the paper's geometric estimate. -/
theorem log_coefficient_four (B : ℕ → A) (a : ℝ) (ha : 0 ≤ a)
    (hB : ∀ i, 0 < i → ‖B i‖ ≤ (2 * a) ^ i) (k : ℕ) :
    ‖logCoefficient B k‖ ≤ (4 * a) ^ k := by
  calc
    _ ≤ 2 ^ (k - 1) * (2 * a) ^ k := log_coefficient_le B (2 * a) hB k
    _ ≤ 2 ^ k * (2 * a) ^ k := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)) (by positivity)
    _ = (4 * a) ^ k := by rw [← mul_pow]; congr 1; ring

end Qatlib.Papers.RandDepth24.MainResults
