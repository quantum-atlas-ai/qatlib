/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarGaussian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-!
# Coordinate moments of a complex product Gaussian

The coordinate and radial Gaussian moments are used together to compute
the Haar overlap moments in Section VII.D of
[Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure WithLp
open scoped BigOperators

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {I : Type} [Fintype I]

/-- The product of complex Gaussian densities weights one coordinate by its squared norm to the
power p. Its unnormalized moment is π to the dimension times p factorial. -/
theorem gkkt_product_gaussian_coordinate_moment (k : I) (p : ℕ) :
    (∫ z : I → ℂ, ‖z k‖ ^ (2 * p) * Real.exp (-(∑ i, ‖z i‖ ^ 2))) =
      Real.pi ^ Fintype.card I * p.factorial := by
  classical
  let f (i : I) (z : ℂ) : ℝ :=
    (if i = k then ‖z‖ ^ (2 * p) else 1) * Real.exp (-(‖z‖ ^ 2))
  have hproduct (z : I → ℂ) :
      (∏ i, f i (z i)) = ‖z k‖ ^ (2 * p) * Real.exp (-(∑ i, ‖z i‖ ^ 2)) := by
    simp only [f, Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k)]
  have hcoord (i : I) :
      (∫ z : ℂ, f i z) = (if i = k then (p.factorial : ℝ) else 1) * Real.pi := by
    by_cases hi : i = k
    · simpa only [f, ite_eq_left hi] using
        (gkkt_complex_gaussian_moment p).trans (mul_comm Real.pi (p.factorial : ℝ))
    · simp only [f, ite_eq_right hi, one_mul]
      simpa using (gkkt_complex_gaussian_moment 0)
  simp_rw [← hproduct]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [hcoord]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k),
    Finset.prod_const, Finset.card_univ, mul_comm]

/-- In complex Euclidean space the Gaussian coordinate moment divided by its mass is p
factorial. The proof transports the product measure by the continuous linear equivalence,
then cancels the common additive Haar normalization. -/
theorem gkkt_euclidean_gaussian_coordinate_moment (k : I) (p : ℕ) :
    (∫ z : EuclideanSpace ℂ I, ‖z k‖ ^ (2 * p) * Real.exp (-(‖z‖ ^ 2))) =
      (p.factorial : ℝ) * ∫ z : EuclideanSpace ℂ I, Real.exp (-(‖z‖ ^ 2)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℂ)).symm
  let μ : Measure (EuclideanSpace ℂ I) := volume
  let ν : Measure (EuclideanSpace ℂ I) := (volume : Measure (I → ℂ)).map e
  let : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have hvol := isAddLeftInvariant_eq_smul ν μ
  have hpos : (0 : ℝ) < (addHaarScalarFactor ν μ : ℝ) :=
    NNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ)
  have hprod (r : ℕ) :
      (∫ z : EuclideanSpace ℂ I, ‖z k‖ ^ (2 * r) * Real.exp (-(‖z‖ ^ 2)) ∂ν) =
        Real.pi ^ Fintype.card I * r.factorial := by
    have hc : Continuous (fun z : EuclideanSpace ℂ I =>
        ‖z k‖ ^ (2 * r) * Real.exp (-(‖z‖ ^ 2))) := by fun_prop
    change (∫ z, ‖z k‖ ^ (2 * r) * Real.exp (-(‖z‖ ^ 2)) ∂Measure.map e volume) = _
    rw [integral_map_of_stronglyMeasurable e.continuous.measurable hc.stronglyMeasurable]
    simp only [EuclideanSpace.norm_sq_eq]
    exact gkkt_product_gaussian_coordinate_moment k r
  have hp := hprod p
  have hzero := hprod 0
  simp only [Nat.mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] at hzero
  rw [hvol, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at hp hzero
  apply mul_left_cancel₀ hpos.ne'
  change (addHaarScalarFactor ν μ : ℝ) *
      (∫ z : EuclideanSpace ℂ I, ‖z k‖ ^ (2 * p) * Real.exp (-(‖z‖ ^ 2)) ∂μ) =
    (addHaarScalarFactor ν μ : ℝ) * ((p.factorial : ℝ) *
      ∫ z : EuclideanSpace ℂ I, Real.exp (-(‖z‖ ^ 2)) ∂μ)
  rw [hp, mul_left_comm, hzero, mul_comm]

end Qatlib.Papers.AmpInvReqTang26.Reductions
