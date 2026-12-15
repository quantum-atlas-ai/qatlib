/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Boolean.BooleanFourier.CubeExpansion.DiscreteDerivative
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Influences and degree truncation on the uniform sign cube

The squared half-difference across an edge defines a coordinate influence for real-valued
functions. The total influence weights each Walsh coefficient by its subset size. The
degree truncation is the orthogonal projection onto multilinear polynomials of bounded
degree. Its discarded energy controls the loss of variance and of influence.
-/

namespace Qatlib.Concepts.BooleanAnalysis.BoundedPolyInfluence

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform squared norm of a function on the cube. -/
noncomputable def meanSquare (f : SignCube ι → ℝ) : ℝ := uniformMean fun x => f x ^ 2

/-- The signed half-difference across the edge at coordinate `i`. -/
noncomputable def edgeDifference (f : SignCube ι → ℝ) (i : ι) (x : SignCube ι) : ℝ :=
  (f x - f (Function.update x i (!x i))) / 2

/-- The uniform mean square of a directional half-difference. -/
noncomputable def influence (f : SignCube ι → ℝ) (i : ι) : ℝ :=
  meanSquare (edgeDifference f i)

/-- The sum of coordinate influences. -/
noncomputable def totalInfluence (f : SignCube ι → ℝ) : ℝ := ∑ i, influence f i

omit [Fintype ι] in
/-- The edge difference equals the fixed-direction derivative with the original sign attached. -/
theorem edge_difference_eq_sign_mul_derivative (f : SignCube ι → ℝ) (i : ι) (x : SignCube ι) :
    edgeDifference f i x = boolSign (x i) * discreteDerivative f i x := by
  have hu := Function.update_eq_self i x
  cases h : x i with
  | false =>
    rw [h] at hu
    simp [edgeDifference, discreteDerivative, boolSign, h, hu, ← neg_div, neg_sub]
  | true =>
    rw [h] at hu
    simp [edgeDifference, discreteDerivative, boolSign, h, hu]

/-- The Walsh expansion of the edge difference retains exactly the modes containing the
flipped coordinate. -/
theorem edge_difference_eq_evaluate (f : SignCube ι → ℝ) (i : ι) :
    edgeDifference f i = evaluate (fun s => if i ∈ s then coefficient f s else 0) := by
  funext x
  rw [edge_difference_eq_sign_mul_derivative, discreteDerivative_eq_sum, Finset.mul_sum]
  unfold evaluate
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s
  · simp only [hi, ite_true]
    rw [show character s x = character (s.erase i) x * boolSign (x i) from
      (Finset.prod_erase_mul s _ hi).symm]
    ac_rfl
  · simp [hi]

/-- A coordinate influence sums the energy of the Walsh modes containing that coordinate. -/
theorem influence_eq_sum (f : SignCube ι → ℝ) (i : ι) :
    influence f i = ∑ s : Finset ι, if i ∈ s then coefficient f s ^ 2 else 0 := by
  rw [influence, edge_difference_eq_evaluate, meanSquare, parseval]
  apply Finset.sum_congr rfl
  intro s _
  rw [coefficient_evaluate]
  by_cases hi : i ∈ s <;> simp [hi]

/-- Adding coordinate influences counts the energy of a Walsh mode once per coordinate in it. -/
theorem total_influence_eq_sum (f : SignCube ι → ℝ) :
    totalInfluence f = ∑ s : Finset ι, (s.card : ℝ) * coefficient f s ^ 2 := by
  simp only [totalInfluence, influence_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ s),
    Finset.sum_const, nsmul_eq_mul]

/-- Weighted squared Walsh coefficients. -/
noncomputable def weightedEnergy (w : Finset ι → ℝ) (f : SignCube ι → ℝ) : ℝ :=
  ∑ s, w s * coefficient f s ^ 2

/-- Parseval expresses the squared norm as Walsh energy with unit weights. -/
theorem mean_square_eq_energy (f : SignCube ι → ℝ) :
    meanSquare f = weightedEnergy (fun _ => 1) f := by
  simp [meanSquare, weightedEnergy, parseval]

/-- Variance is the energy in all nonconstant modes. -/
theorem variance_eq_energy (f : SignCube ι → ℝ) :
    uniformVariance f = weightedEnergy (fun s => if s = ∅ then 0 else 1) f := by
  rw [variance_eq_sum_coefficients, weightedEnergy,
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (∅ : Finset ι))]
  simp only [ite_true, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro s hs
  simp [(Finset.mem_erase.mp hs).1]

/-- Coordinate influence is the energy of the indicator for subsets containing the coordinate. -/
theorem influence_eq_energy (f : SignCube ι → ℝ) (i : ι) :
    influence f i = weightedEnergy (fun s => if i ∈ s then 1 else 0) f := by
  simp only [influence_eq_sum, weightedEnergy, ite_mul, one_mul, zero_mul]

/-- Total influence is the energy weighted by cardinality. -/
theorem total_influence_eq_energy (f : SignCube ι → ℝ) :
    totalInfluence f = weightedEnergy (fun s => (s.card : ℝ)) f :=
  total_influence_eq_sum f

/-- Pointwise ordered weights give ordered spectral energies. -/
theorem weighted_energy_mono (f : SignCube ι → ℝ) {w v : Finset ι → ℝ}
    (h : ∀ s, w s ≤ v s) : weightedEnergy w f ≤ weightedEnergy v f :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s) (sq_nonneg _)

/-- The cube Poincaré inequality for arbitrary real functions. -/
theorem variance_le_total_influence (f : SignCube ι → ℝ) :
    uniformVariance f ≤ totalInfluence f := by
  rw [variance_eq_energy, total_influence_eq_energy]
  refine weighted_energy_mono f fun s => ?_
  by_cases hs : s = ∅
  · simp [hs]
  · have hcard : 1 ≤ s.card := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hs)
    simp only [show (if s = ∅ then 0 else (1 : ℝ)) = 1 by simp [hs]]
    exact_mod_cast hcard

/-- A real function is of degree at most `d` if every larger square-free monomial vanishes. -/
def HasDegree (d : ℕ) (f : SignCube ι → ℝ) : Prop :=
  ∀ s : Finset ι, d < s.card → coefficient f s = 0

/-- The total influence is at most the degree times the variance. -/
theorem total_influence_le_degree_mul_variance (f : SignCube ι → ℝ) (d : ℕ)
    (hd : HasDegree d f) : totalInfluence f ≤ d * uniformVariance f := by
  rw [total_influence_eq_sum, variance_eq_energy, weightedEnergy, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s = ∅
  · simp [hs]
  by_cases hcard : s.card ≤ d
  · simp only [show (if s = ∅ then 0 else (1 : ℝ)) = 1 by simp [hs], one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
  · simp [hd s (Nat.lt_of_not_ge hcard)]

/-- Pointwise magnitude bounds pass to the uniform mean square. -/
theorem mean_square_le_of_abs_le (f : SignCube ι → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ x, |f x| ≤ r) : meanSquare f ≤ r ^ 2 := by
  have hp : 0 < (Fintype.card (SignCube ι) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [meanSquare, uniformMean, div_le_iff₀ hp]
  calc
    _ ≤ ∑ _x : SignCube ι, r ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← sq_abs (f x), pow_two, pow_two]
      exact mul_le_mul (hf x) (hf x) (abs_nonneg _) hr
    _ = _ := by simp [mul_comm]

/-- For a polynomial with values in `[-1,1]`, total influence is bounded by its degree. -/
theorem total_influence_le_degree_of_bounded (f : SignCube ι → ℝ) (d : ℕ)
    (hd : HasDegree d f) (hf : ∀ x, |f x| ≤ 1) : totalInfluence f ≤ d := by
  have hv : uniformVariance f ≤ meanSquare f := by
    rw [variance_eq_energy, mean_square_eq_energy]
    exact weighted_energy_mono f fun s => by split <;> norm_num
  have hf₂ : meanSquare f ≤ 1 := by simpa using mean_square_le_of_abs_le f 1 zero_le_one hf
  exact (total_influence_le_degree_mul_variance f d hd).trans
    (by simpa using mul_le_mul_of_nonneg_left (hv.trans hf₂) (Nat.cast_nonneg d))

/-- Keep only the monomials of cardinality at most the requested degree. -/
noncomputable def truncate (d : ℕ) (f : SignCube ι → ℝ) : SignCube ι → ℝ :=
  evaluate fun s => if s.card ≤ d then coefficient f s else 0

/-- A truncation has the original low-degree coefficients and vanishing high-degree coefficients. -/
@[simp] theorem coefficient_truncate (d : ℕ) (f : SignCube ι → ℝ) (s : Finset ι) :
    coefficient (truncate d f) s = if s.card ≤ d then coefficient f s else 0 :=
  coefficient_evaluate _ _

/-- The truncated polynomial has the advertised degree. -/
theorem has_degree_truncate (d : ℕ) (f : SignCube ι → ℝ) : HasDegree d (truncate d f) :=
  fun s hs => by simp [Nat.not_le_of_lt hs]

/-- Fourier analysis is compatible with pointwise subtraction. -/
theorem coefficient_sub (f g : SignCube ι → ℝ) (s : Finset ι) :
    coefficient (fun x => f x - g x) s = coefficient f s - coefficient g s := by
  simp only [coefficient, uniformMean, sub_mul, Finset.sum_sub_distrib, sub_div]

/-- The discarded part of the input function after degree truncation. -/
noncomputable def residual (d : ℕ) (f : SignCube ι → ℝ) : SignCube ι → ℝ :=
  fun x => f x - truncate d f x

/-- The residual has exactly the high-degree coefficients. -/
@[simp] theorem coefficient_residual (d : ℕ) (f : SignCube ι → ℝ) (s : Finset ι) :
    coefficient (residual d f) s = if s.card ≤ d then 0 else coefficient f s := by
  change coefficient (fun x => f x - truncate d f x) s = _
  rw [coefficient_sub, coefficient_truncate]
  split <;> simp

/-- Orthogonal truncation splits every diagonal Fourier energy exactly. -/
theorem weighted_energy_truncate_add_residual (w : Finset ι → ℝ) (d : ℕ)
    (f : SignCube ι → ℝ) :
    weightedEnergy w (truncate d f) + weightedEnergy w (residual d f) = weightedEnergy w f := by
  rw [weightedEnergy, weightedEnergy, weightedEnergy, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card ≤ d <;> simp [h]

/-- In uniform mean square the truncation is at least as accurate as any degree-`d` polynomial. -/
theorem residual_optimal (d : ℕ) (f g : SignCube ι → ℝ) (hg : HasDegree d g) :
    meanSquare (residual d f) ≤ meanSquare (fun x => f x - g x) := by
  simp only [meanSquare, parseval]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [coefficient_residual, coefficient_sub]
  by_cases hs : s.card ≤ d
  · simpa only [hs, ite_true, zero_pow (by decide : 2 ≠ 0)] using
      sq_nonneg (coefficient f s - coefficient g s)
  · simp [hs, hg s (Nat.lt_of_not_ge hs)]

/-- The variance lost to truncation equals the uniform squared residual error. -/
theorem variance_truncate_loss (d : ℕ) (f : SignCube ι → ℝ) :
    uniformVariance f - uniformVariance (truncate d f) = meanSquare (residual d f) := by
  rw [variance_eq_energy, variance_eq_energy, mean_square_eq_energy]
  have h := weighted_energy_truncate_add_residual (fun s : Finset ι => if s = ∅ then 0 else 1) d f
  rw [← h, add_sub_cancel_left]
  unfold weightedEnergy
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s = ∅
  · subst s
    have hz : coefficient (residual d f) (∅ : Finset ι) = 0 := by
      rw [coefficient_residual]
      simp
    simp only [hz, ite_true, one_mul, zero_mul, zero_pow (by decide : 2 ≠ 0)]
  · simp [hs]

/-- The maximum loss of a coordinate influence is the uniform squared residual error. -/
theorem influence_truncate_loss_le (d : ℕ) (f : SignCube ι → ℝ) (i : ι) :
    influence f i - influence (truncate d f) i ≤ meanSquare (residual d f) := by
  rw [influence_eq_energy, influence_eq_energy, mean_square_eq_energy,
    ← weighted_energy_truncate_add_residual _ d f, add_sub_cancel_left]
  exact weighted_energy_mono _ fun s => by split <;> norm_num

/-- The total influence loss is the residual energy weighted by subset size and is bounded by
the number of coordinates times the uniform squared error. -/
theorem total_influence_truncate_loss_le (d : ℕ) (f : SignCube ι → ℝ) :
    totalInfluence f - totalInfluence (truncate d f) ≤
      (Fintype.card ι : ℝ) * meanSquare (residual d f) := by
  rw [total_influence_eq_energy, total_influence_eq_energy, mean_square_eq_energy,
    ← weighted_energy_truncate_add_residual _ d f, add_sub_cancel_left]
  simp only [weightedEnergy, Finset.mul_sum, one_mul]
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ s)) (sq_nonneg _)

/-- A degree-`d` approximation with uniform squared error at most `ε` certifies the
variance and influence losses of the canonical degree truncation. -/
theorem truncate_losses_of_approximation (d : ℕ) (f g : SignCube ι → ℝ) (hg : HasDegree d g)
    (ε : ℝ) (hε : meanSquare (fun x => f x - g x) ≤ ε) :
    uniformVariance f - uniformVariance (truncate d f) ≤ ε ∧
      (∀ i, influence f i - influence (truncate d f) i ≤ ε) ∧
      totalInfluence f - totalInfluence (truncate d f) ≤ (Fintype.card ι : ℝ) * ε := by
  have h := (residual_optimal d f g hg).trans hε
  exact ⟨(variance_truncate_loss d f).le.trans h,
    fun i => (influence_truncate_loss_le d f i).trans h,
    (total_influence_truncate_loss_le d f).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))⟩

end Qatlib.Concepts.BooleanAnalysis.BoundedPolyInfluence
