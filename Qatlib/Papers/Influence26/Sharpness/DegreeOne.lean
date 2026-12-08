/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.Bridge.Fourier
public import Qatlib.Papers.Influence26.InfluenceBound.Row.Degree
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# The variance exponent for affine functions of cube coordinates

[Turturean2026], §9.2. The input signs and the uniform flip influence use the conventions
of the influence bound. The formulas retain the constant term in an affine score.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26.Sharpness

open scoped BigOperators
open InfluenceBound (HasDegreeLE flipSet)
open InfluenceBound.Bridge (dict)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A weighted sum of the input signs, with zero constant term. -/
noncomputable def signSum (a : ι → ℝ) (x : InfluenceBound.Cube ι) : ℝ :=
  ∑ i, a i * dict i x

/-- Every weighted sum of signs has Fourier degree at most one. -/
theorem signSum_degree (a : ι → ℝ) : HasDegreeLE (signSum a) 1 :=
  InfluenceBound.Row.hasDegreeLE_sum Finset.univ (fun i x => a i * dict i x)
    (fun i _ => InfluenceBound.Row.hasDegreeLE_const_mul _ (InfluenceBound.Bridge.dict_hasDegreeLE_one i))

/-- The uniform sum of a centered linear score against one coordinate extracts its coefficient. -/
private theorem signSum_coordinate (a : ι → ℝ) (j : ι) :
    (∑ x : InfluenceBound.Cube ι, signSum a x * dict j x) =
      a j * (2 : ℝ) ^ Fintype.card ι := by
  classical
  calc
    _ = ∑ x : InfluenceBound.Cube ι, ∑ i, a i * (dict i x * dict j x) := by
      simp only [signSum, Finset.sum_mul, mul_assoc]
    _ = ∑ i, a i * ∑ x : InfluenceBound.Cube ι, dict i x * dict j x := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [InfluenceBound.Bridge.dict_eq_chi, InfluenceBound.Bridge.sum_chi_mul_chi_cube]
      simp [mul_ite]

/-- The affine score has mean equal to its constant term under uniform signs. -/
theorem affine_mean (a : ι → ℝ) (b : ℝ) :
    InfluenceBound.mean (fun x => b + signSum a x) = b := by
  have hz : (∑ x : InfluenceBound.Cube ι, signSum a x) = 0 := by
    unfold signSum
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [InfluenceBound.Bridge.sum_dict]
  simp only [InfluenceBound.mean, Finset.sum_add_distrib, hz, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, InfluenceBound.Bridge.card_cube]
  field_simp

/-- Orthogonality gives the sum of squared coefficients as the variance of an affine score. -/
theorem affine_variance (a : ι → ℝ) (b : ℝ) :
    InfluenceBound.variance (fun x => b + signSum a x) = ∑ i, (a i) ^ 2 := by
  classical
  have he (x : InfluenceBound.Cube ι) :
      (signSum a x) ^ 2 = ∑ j, a j * (signSum a x * dict j x) := by
    calc
      _ = signSum a x * ∑ j, a j * dict j x := by simp only [sq, signSum]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold InfluenceBound.variance
  simp only [affine_mean, add_sub_cancel_left, he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, signSum_coordinate, ← mul_assoc, ← sq, ← Finset.sum_mul]
  field_simp

/-- Flipping a coordinate changes an affine score by exactly twice its signed summand. -/
theorem signSum_sub_flip (a : ι → ℝ) (j : ι) (x : InfluenceBound.Cube ι) :
    signSum a x - signSum a (flipSet x {j}) = 2 * a j * dict j x := by
  classical
  unfold signSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [InfluenceBound.Bridge.dict_flip]
    ring
  · intro i _ hij
    simp [dict, InfluenceBound.Bridge.flipSet_singleton_ne x hij]
  · simp

/-- Coordinate influence of an affine score is its squared coefficient. -/
theorem affine_influence (a : ι → ℝ) (b : ℝ) (j : ι) :
    InfluenceBound.inflR (fun x => b + signSum a x) j = (a j)^2 := by
  have hp (x : InfluenceBound.Cube ι) :
      (((b + signSum a x) - (b + signSum a (flipSet x {j}))) / 2)^2 = (a j)^2 := by
    rw [add_sub_add_left_eq_sub, signSum_sub_flip]
    calc
      _ = (a j)^2 * (dict j x)^2 := by ring
      _ = _ := by rw [InfluenceBound.Bridge.dict_sq, mul_one]
  simp only [InfluenceBound.inflR, hp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, InfluenceBound.Bridge.card_cube]
  field_simp

omit [DecidableEq ι] in
/-- Uniform absolute boundedness of an affine score bounds the one-norm of its slope. -/
theorem affine_l1_le_one (a : ι → ℝ) (b : ℝ)
    (h : ∀ x, |b + signSum a x| ≤ 1) : ∑ j, |a j| ≤ 1 := by
  classical
  let x : InfluenceBound.Cube ι := fun j => decide (a j < 0)
  have hp : signSum a x = ∑ j, |a j| := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j < 0
    · simp [x, dict, hj, abs_of_neg hj]
    · simp [x, dict, hj, abs_of_nonneg (le_of_not_gt hj)]
  have hm : signSum a (fun i => !(x i)) = -(∑ j, |a j|) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j < 0
    · simp [x, dict, hj, abs_of_neg hj]
    · simp [x, dict, hj, abs_of_nonneg (le_of_not_gt hj)]
  have hu := (abs_le.mp (h x)).2
  have hl := (abs_le.mp (h (fun i => !(x i)))).1
  rw [hp] at hu
  rw [hm] at hl
  linarith

/-- Among bounded affine scores a coordinate achieves influence at least the squared variance. -/
theorem affine_has_influential_coordinate [Nonempty ι] (a : ι → ℝ) (b : ℝ)
    (h : ∀ x, |b + signSum a x| ≤ 1) :
    ∃ j, InfluenceBound.variance (fun x => b + signSum a x)^2 ≤
      InfluenceBound.inflR (fun x => b + signSum a x) j := by
  classical
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|) Finset.univ_nonempty
  have hsum : (∑ i, (a i)^2) ≤ |a j| := by
    calc
      _ ≤ ∑ i, |a j| * |a i| := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ = |a i| * |a i| := by rw [← sq, sq_abs]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hmax i hi) (abs_nonneg _)
      _ = |a j| * (∑ i, |a i|) := (Finset.mul_sum ..).symm
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (affine_l1_le_one a b h) (abs_nonneg (a j))
  refine ⟨j, ?_⟩
  rw [affine_variance, affine_influence, ← sq_abs (a j)]
  exact pow_le_pow_left₀ (by positivity) hsum 2

/-- The average of n positive or negative unit signs attains the exponent-two bound exactly. -/
theorem equal_weight_affine_sharpness {n : ℕ} (hn : 0 < n) (j : Fin n) :
    let f := fun x : InfluenceBound.Cube (Fin n) => (0 : ℝ) + signSum (fun _ => (1 : ℝ) / n) x
    InfluenceBound.variance f = 1 / (n : ℝ) ∧
      InfluenceBound.inflR f j = (1 / (n : ℝ)) ^ 2 := by
  dsimp only
  rw [affine_variance, affine_influence]
  constructor
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  · rfl

end Qatlib.Papers.Influence26.Sharpness
