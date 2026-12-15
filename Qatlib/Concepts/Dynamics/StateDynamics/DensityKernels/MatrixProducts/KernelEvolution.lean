/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.DensityKernels.MatrixProducts.SchurGenerators
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula

@[expose] public section

/-!
# Product-formula simulation and kernel matrix elements

The ordered Lie formula for a real weighted density polynomial has an
operator-norm error bounded by the square of the coefficient L1 mass. The
observable here is a complex matrix element between Euclidean vectors.
The conditional estimate also accepts an implementation with a certified
operator error relative to the ordered Lie formula. The theorem tracks that
error separately from the analytic splitting error.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.DensityKernels.MatrixProducts

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.ReferenceError.RefTraceError
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-- An ordered product formula for the weighted density terms, with equal time segments. -/
noncomputable def densityLieFormula {d m : ℕ} (ρ : Operator d) (p : Fin m → DensityProduct)
    (c : Fin m → ℝ) (t : ℝ) (r : ℕ) : Operator d :=
  pfFamily (fun j => weightedTerm ρ (p j) (c j)) t r

/-- The formula consists of unitary factors at real times. -/
theorem density_lie_formula_unitary {d m : ℕ} {ρ : Operator d} (hρ : ρ.PosSemidef)
    (p : Fin m → DensityProduct) (c : Fin m → ℝ) (t : ℝ) (r : ℕ) :
    densityLieFormula ρ p c t r ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  (product_formula_actual_word_and_tariffs d m r _ t (fun _ => 0)
    (fun j => weighted_term_hermitian hρ (p j) (c j))).1

/-- The ordered-pair commutator sum is at most twice the square of the coefficient mass. -/
private theorem weighted_commutator_sum_le {d m : ℕ} {ρ : Operator d}
    (hρ : IsDensityOperator ρ) (p : Fin m → DensityProduct) (c : Fin m → ℝ) :
    pfCommutatorSum (fun j => weightedTerm ρ (p j) (c j)) ≤ 2 * (∑ j, |c j|) ^ 2 := by
  calc
    _ ≤ ∑ j : Fin m, ∑ k : Fin m, 2 * (|c j| * |c k|) := by
      unfold pfCommutatorSum
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      split_ifs
      · let A := weightedTerm ρ (p j) (c j)
        let B := weightedTerm ρ (p k) (c k)
        change ‖A * B - B * A‖ ≤ _
        calc
          _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
          _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ |c j| * |c k| + |c k| * |c j| := by
            have hA : ‖A‖ ≤ |c j| := weighted_term_op_norm_le hρ (p j) (c j)
            have hB : ‖B‖ ≤ |c k| := weighted_term_op_norm_le hρ (p k) (c k)
            gcongr
          _ = _ := by ring
      · positivity
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two, ← mul_assoc]

/-- With positive segment count the Euclidean operator error is at most
`t² / r` times the square of the coefficient L1 mass, uniformly in the density input. -/
theorem density_lie_formula_error {d m r : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (p : Fin m → DensityProduct) (c : Fin m → ℝ) (t : ℝ) (hr : 0 < r) :
    ‖densityLieFormula ρ p c t r - HamiltonianEvolution (densityGenerator ρ p c) t‖ ≤
      t ^ 2 / (r : ℝ) * (∑ j, |c j|) ^ 2 := by
  refine (product_formula_finite_family_segmented d m r _ t hr
    (fun j => weighted_term_hermitian hρ.1 (p j) (c j))).trans ?_
  refine (mul_le_mul_of_nonneg_left (weighted_commutator_sum_le hρ p c) (by positivity)).trans_eq ?_
  have hr₀ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr)
  field_simp

/-- The same Lie formula simulates conjugation on every input, including an arbitrary
finite reference register, in trace norm. -/
theorem density_lie_reference_error {d m r : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (p : Fin m → DensityProduct) (c : Fin m → ℝ) (t : ℝ) (hr : 0 < r) (a : ℕ)
    (X : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) :
    let U := TensorGate (densityLieFormula ρ p c t r) (1 : Operator a)
    let V := TensorGate (HamiltonianEvolution (densityGenerator ρ p c) t) (1 : Operator a)
    (U * X * Uᴴ - V * X * Vᴴ).traceNorm ≤
      2 * (t ^ 2 / (r : ℝ) * (∑ j, |c j|) ^ 2) * X.traceNorm := by
  dsimp only
  refine (finite_reference_conjugation_error _ _ a X
    (density_lie_formula_unitary hρ.1 p c t r)
    (Qatlib.Foundations.PureStateMath.hamiltonianEvolution_unitary
      (density_generator_hermitian hρ.1 p c) t)).trans ?_
  have h := density_lie_formula_error hρ p c t hr
  have hX := Matrix.traceNorm_nonneg X
  gcongr

/-- A complex kernel matrix element obtained by applying a matrix between Euclidean vectors. -/
noncomputable def kernelAmplitude {d : ℕ} (U : Operator d)
    (x y : EuclideanSpace ℂ (Fin d)) : ℂ :=
  ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) U y⟫_ℂ

/-- An operator-norm error bound controls every kernel matrix element. -/
theorem kernel_amplitude_error {d : ℕ} (U V : Operator d)
    (x y : EuclideanSpace ℂ (Fin d)) :
    ‖kernelAmplitude U x y - kernelAmplitude V x y‖ ≤ ‖x‖ * ‖y‖ * ‖U - V‖ := by
  let toCLM := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
  have hsub : toCLM U y - toCLM V y = toCLM (U - V) y := by
    rw [map_sub, _root_.sub_apply]
  change ‖⟪x, toCLM U y⟫_ℂ - ⟪x, toCLM V y⟫_ℂ‖ ≤ _
  rw [← inner_sub_right, hsub]
  calc
    _ ≤ ‖x‖ * ‖toCLM (U - V) y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖U - V‖ * ‖y‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← Matrix.l2_opNorm_toEuclideanCLM (U - V)]
      exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

/-- With coefficient mass at most one, a certified implementation of the ordered word
gives a uniform kernel error on all Euclidean unit-ball inputs. -/
theorem kernel_inference_of_lie_certificate {d m r : ℕ} {ρ : Operator d}
    (hρ : IsDensityOperator ρ) (p : Fin m → DensityProduct) (c : Fin m → ℝ)
    (hc : (∑ j, |c j|) ≤ 1) (t : ℝ) (hr : 0 < r)
    (U : Operator d) (ε : ℝ) (hU : ‖U - densityLieFormula ρ p c t r‖ ≤ ε) :
    ∀ x y : EuclideanSpace ℂ (Fin d), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖kernelAmplitude U x y -
        kernelAmplitude (HamiltonianEvolution (densityGenerator ρ p c) t) x y‖ ≤
          ε + t ^ 2 / (r : ℝ) := by
  intro x y hx hy
  have hs : 0 ≤ ∑ j, |c j| := Finset.sum_nonneg fun j _ => abs_nonneg (c j)
  have ht : 0 ≤ t ^ 2 / (r : ℝ) := by positivity
  let F := densityLieFormula ρ p c t r
  let V := HamiltonianEvolution (densityGenerator ρ p c) t
  have hsplit : ‖F - V‖ ≤ t ^ 2 / (r : ℝ) := by
    refine (density_lie_formula_error hρ p c t hr).trans ?_
    exact mul_le_of_le_one_right ht (pow_le_one₀ hs hc)
  have htotal : ‖U - V‖ ≤ ε + t ^ 2 / (r : ℝ) := by
    rw [show U - V = (U - F) + (F - V) by abel]
    exact (norm_add_le _ _).trans (add_le_add hU hsplit)
  exact (kernel_amplitude_error U V x y).trans
    ((mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)).trans htotal)

end Qatlib.Concepts.DensityKernels.MatrixProducts
