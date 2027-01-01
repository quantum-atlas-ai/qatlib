/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.WeightedConvolution
public import Qatlib.Papers.SwitchAdiab12.MainResults.ConvProbe

@[expose] public section

/-!
# A correction to Lemma V.4

The sums in [ElgartHagedorn2012SwitchAdiab, (V.12)–(V.13)] allow zero
indices. The original two counterexamples are in `ConvProbe`. Restoring
both ends at each binomial split gives a valid factor κ + 2, including
the case of order zero.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.EndpointCorrection

open Finset Weights

/-- The constant from the printed lemma becomes twice the full geometric sum
once the two omitted end terms are restored. -/
theorem constant (β : ℝ) (hβ : 1 < β) :
    ConvProbe.kappa β + 2 = 2 / (1 - (4 : ℝ) ^ (-(β - 1))) := by
  have hq : (4 : ℝ) ^ (-(β - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1
    norm_num
  unfold ConvProbe.kappa
  rw [show -(β - 3 / 2) = 1 / 2 + -(β - 1) by ring, Real.rpow_add (by norm_num), ht]
  field_simp
  ring

private theorem lift (β : ℝ) (hβ : 1 < β) (k n d : ℕ) (f : ℕ → ℝ)
    (h : ∀ i, f i ≤ (ConvProbe.kappa β + 2) ^ d * growth β i) :
    (∑ i ∈ range (k + 1), (k.choose i : ℝ) * growth β (i + n) * f (k - i)) ≤
      (ConvProbe.kappa β + 2) ^ (d + 1) * growth β (k + n) := by
  let c := ConvProbe.kappa β + 2
  have hc : 0 ≤ c := by
    rw [show c = _ from constant β hβ]
    exact div_nonneg (by norm_num) (sub_nonneg.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)).le)
  calc
    _ ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) * growth β (i + n) *
          (c ^ d * growth β (k - i)) := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h (k - i))
        (mul_nonneg (Nat.cast_nonneg _) (growth_pos _ _).le)
    _ = c ^ d * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * growth β (i + n) *
          growth β (k - i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ c ^ d * (c * growth β (k + n)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc d)
      rw [show c = _ from constant β hβ]
      exact shifted_sum β hβ k n
    _ = _ := by rw [pow_succ, mul_assoc]

/-- For every exponent above one and every nonnegative shift n, the full
three-index sum in (V.12) is bounded by the squared corrected constant
times the Gevrey weight of order k + n. -/
theorem triple (β : ℝ) (hβ : 1 < β) (k n : ℕ) :
    (∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1),
        ((k.factorial : ℝ) / (i.factorial * j.factorial * (k - i - j).factorial : ℝ)) *
          growth β (i + n) * growth β j * growth β (k - i - j)) ≤
      (ConvProbe.kappa β + 2) ^ 2 * growth β (k + n) := by
  let f (l : ℕ) := ∑ j ∈ range (l + 1), (l.choose j : ℝ) * growth β j * growth β (l - j)
  have hf (l : ℕ) : f l ≤ (ConvProbe.kappa β + 2) ^ 1 * growth β l := by
    rw [constant β hβ, pow_one]
    simpa only [Nat.add_zero] using shifted_sum β hβ l 0
  refine le_trans (le_of_eq ?_) (lift β hβ k n 1 f hf)
  refine sum_congr rfl fun i hi => ?_
  dsimp only [f]
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi)),
    Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hj))]
  have hf₀ : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The four-index inequality in (V.13) holds for the same range of orders
and shifts with one corrected constant for each of its three splits. -/
theorem quadruple (β : ℝ) (hβ : 1 < β) (k n : ℕ) :
    (∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1), ∑ l ∈ range (k - i - j + 1),
        ((k.factorial : ℝ) /
          (i.factorial * j.factorial * l.factorial * (k - i - j - l).factorial : ℝ)) *
          growth β (i + n) * growth β j * growth β l * growth β (k - i - j - l)) ≤
      (ConvProbe.kappa β + 2) ^ 3 * growth β (k + n) := by
  let f (m : ℕ) := ∑ j ∈ range (m + 1), ∑ l ∈ range (m - j + 1),
    ((m.factorial : ℝ) / (j.factorial * l.factorial * (m - j - l).factorial : ℝ)) *
      growth β j * growth β l * growth β (m - j - l)
  have hf (m : ℕ) : f m ≤ (ConvProbe.kappa β + 2) ^ 2 * growth β m := by
    simpa only [Nat.add_zero] using triple β hβ m 0
  refine le_trans (le_of_eq ?_) (lift β hβ k n 2 f hf)
  refine sum_congr rfl fun i hi => ?_
  dsimp only [f]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hf₀ : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

end Qatlib.Papers.SwitchAdiab12.MainResults.EndpointCorrection
