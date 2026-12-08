/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Normalized overlap of noisy rational-function readouts

[HallgrenEtAl2005], proof of Theorem 2, pp. 425–426, passes from pointwise
phase noise to a bound on a normalized overlap. We track the factor
given by the number of inputs and separately account for exceptional
points such as poles. A corrected strict sine contraction suffices
for the subsequent large-field step. The character-sum estimate and
POVM construction are outside this module.

* [Conference chapter](https://doi.org/10.1007/11533719_43)
-/

namespace Qatlib.Papers.NoisyRational05

open scoped BigOperators

/-- A phase-error bound on good inputs and an explicit error on the remainder
control the normalized noisy overlap. The clean sum omits the remaining inputs. -/
theorem normalized_overlap_le {A : Type*} [Fintype A] [DecidableEq A]
    (good : Finset A) (noisy clean : A → ℂ) (δ exception bound : ℝ)
    (hgood : ∀ x ∈ good, ‖noisy x - clean x‖ ≤ δ)
    (hbad : ∀ x ∉ good, ‖noisy x‖ ≤ exception)
    (hclean : ‖∑ x ∈ good, clean x‖ ≤ bound) :
    ‖∑ x, noisy x‖ / (Fintype.card A : ℝ) ≤
      bound / (Fintype.card A : ℝ) +
        ((good.card : ℝ) * δ + ((Finset.univ \ good).card : ℝ) * exception) /
          (Fintype.card A : ℝ) := by
  classical
  have hsum : (∑ x, noisy x) = (∑ x ∈ good, clean x) +
      ((∑ x ∈ good, (noisy x - clean x)) + ∑ x ∈ Finset.univ \ good, noisy x) := by
    rw [← Finset.sum_sdiff (f := noisy) (Finset.subset_univ good)]
    rw [Finset.sum_sub_distrib]
    abel
  have herr := (norm_sum_le good (fun x => noisy x - clean x)).trans
    (Finset.sum_le_sum hgood)
  have hex := (norm_sum_le (Finset.univ \ good) noisy).trans
    (Finset.sum_le_sum (fun x hx => hbad x (Finset.mem_sdiff.mp hx).2))
  simp only [Finset.sum_const, nsmul_eq_mul] at herr hex
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [hsum]
  exact (norm_add_le _ _).trans
    (add_le_add hclean ((norm_add_le _ _).trans (add_le_add herr hex)))

/-- For positive noise slack, the sine estimate yields a constant strictly
below one, sufficient to absorb a vanishing finite-field error. -/
theorem phase_noise_contraction {ε : ℝ} (hε : 0 < ε) :
    2 * Real.sin ((2 : ℝ) ^ (-ε) * Real.pi / 6) < 1 := by
  have hpow : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpos : 0 ≤ (2 : ℝ) ^ (-ε) := Real.rpow_nonneg (by norm_num) _
  have hangle : 0 ≤ (2 : ℝ) ^ (-ε) * Real.pi / 6 :=
    div_nonneg (mul_nonneg hpos Real.pi_pos.le) (by norm_num)
  have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (x := (2 : ℝ) ^ (-ε) * Real.pi / 6) (y := Real.pi / 6)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by nlinarith [mul_pos (sub_pos.mpr hpow) Real.pi_pos])
  rw [Real.sin_pi_div_six] at hsin
  linarith

/-- At noise slack one quarter, the printed linear upper bound on p. 425
is strictly smaller than the sine term. -/
theorem printed_sine_bound_fails :
    1 - (1 / 4 : ℝ) < 2 * Real.sin ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi / 6) := by
  have hpow := Real.rpow_lt_rpow_of_neg (x := (2 : ℝ)) (y := (5 / 4 : ℝ) ^ (4 : ℕ))
    (by norm_num) (by norm_num) (show -(1 / 4 : ℝ) < 0 by norm_num)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 5 / 4) 4,
    show ((4 : ℕ) : ℝ) * (-(1 / 4 : ℝ)) = -1 by norm_num,
    Real.rpow_neg_one] at hpow
  have hlow : (2 / 5 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi / 6 := by
    have hpi := Real.pi_gt_three
    have hpow' : (4 / 5 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      norm_num at hpow ⊢
      exact hpow
    nlinarith [mul_pos (sub_pos.mpr hpow') Real.pi_pos]
  have hupper : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.pi / 6 ≤ Real.pi / 2 := by
    have hpow' : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    nlinarith [mul_pos (sub_pos.mpr hpow') Real.pi_pos]
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ (2 / 5 : ℝ)) hupper hlow
  have hsmall := Real.sin_gt_sub_cube (show (0 : ℝ) < 2 / 5 by norm_num)
  norm_num at hsmall ⊢
  linarith

end Qatlib.Papers.NoisyRational05
