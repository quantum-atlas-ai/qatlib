/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PrecondQLS20.MainResults.InverseAssembly
import Qatlib.Papers.PrecondQLS20.MainResults.ResolventEstimates
import Qatlib.Papers.PrecondQLS20.MainResults.SolutionReadout
import Qatlib.Papers.PrecondQLS20.MainResults.FastInversion.SourceFastInversion

/-! Consumer checks for finite-dimensional preconditioned inverse and readout estimates. -/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.PrecondQLS20
open Qatlib.Papers.PrecondQLS20.MainResults
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.EncodingCore

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- The concrete two-dimensional scalar matrix used for the shifted systems. -/
private noncomputable def scalarMatrix (z : ℂ) : M :=
  Matrix.diagonal fun _ => z

/-- The determinant of a two-dimensional scalar matrix is the square of its entry. -/
private theorem det_scalarMatrix (z : ℂ) : (scalarMatrix z).det = z ^ 2 := by
  simp [scalarMatrix, pow_two]

/-- The system with both summands equal to the identity is twice the identity. -/
private theorem sum_identity : (1 : M) + 1 = scalarMatrix 2 := by
  ext i j
  by_cases h : i = j <;> norm_num [scalarMatrix, h]

/-- The identity system with the identity perturbation is invertible. -/
private theorem sum_identity_unit : IsUnit ((1 : M) + 1).det := by
  rw [sum_identity, det_scalarMatrix]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The inverse of the scalar system is the pointwise inverse of its diagonal. -/
private theorem inverse_scalarMatrix (z : ℂ) : (scalarMatrix z)⁻¹ = scalarMatrix z⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, scalarMatrix]
  · apply Matrix.inv_eq_right_inv
    simp [scalarMatrix, hz]

/-- A bound on the scalar entry gives the corresponding spectral norm bound. -/
private theorem norm_scalarMatrix_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ ≤ r) :
    ‖scalarMatrix z‖ ≤ r := by
  rw [scalarMatrix, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr]
  exact fun _ => hz

/-- A standard basis state gives a unit right-hand side of the two-dimensional system. -/
private theorem unit_rhs : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  simp

example :
    ‖(1 + (1 : ℝ) * 1)⁻¹ • act (1 + (1 : M)⁻¹ * 1)
      (EuclideanSpace.single 0 1)‖ ≤ 1 := by
  have hi : ‖(1 : M)‖ ≤ 1 := norm_one_matrix
  simpa only [unit_rhs] using
    (normalized_preconditioner_bounds (1 : M) 1 (by simp) sum_identity_unit
      (by simp) hi (EuclideanSpace.single 0 1)).2

example :
    BlockEncoding ((1 : M) + 1)⁻¹
      (independentLiftLeft (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *
        independentLiftRight (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
      (jointEncodingFiber (0 : Fin 2) (0 : Fin 2))
      (jointEncodingFiber (0 : Fin 2) (0 : Fin 2)) (4 / 3) 1 := by
  let F := encodingFiber (0 : Fin 2) (I := Fin 2)
  have hi : IsIsometry F := encodingFiber_isIsometry _
  have hc : compress F (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) F = 1 := by
    simpa [compress, IsIsometry] using hi
  have hV : BlockEncoding (1 : M)⁻¹ 1 F F 1 0 :=
    ⟨one_mem _, hi, hi, by norm_num, le_rfl, by simp [hc]⟩
  have hU : BlockEncoding (1 + (1 : M)⁻¹ * 1)⁻¹ 1 F F (4 / (3 * 1)) (1 / 1) := by
    refine ⟨one_mem _, hi, hi, by norm_num, by norm_num, ?_⟩
    rw [hc, inv_one, one_mul, sum_identity, inverse_scalarMatrix]
    have heq : scalarMatrix (2 : ℂ)⁻¹ - (4 / (3 * 1) : ℝ) • (1 : M) =
        scalarMatrix (-(5 / 6) : ℂ) := by
      ext i j
      by_cases h : i = j <;> norm_num [scalarMatrix, Complex.real_smul, h]
    rw [heq]
    apply norm_scalarMatrix_le <;> norm_num [norm_div]
  simpa only [mul_one] using
    preconditioned_inverse_block_encoding (0 : Fin 2) (0 : Fin 2) (1 : M) 1
      (by simp) 1 1 hU hV

set_option maxHeartbeats 500000 in
example :
    ∃ E : QubitBlockEncoding 1 1 ((1 : M) + 1)⁻¹ 1 0,
      let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      let y := act ((1 : M) + 1)⁻¹ b
      let w := act (compress E.L E.U E.R) b
      0 < ‖w‖ ∧
        ‖‖y‖⁻¹ • y - ‖w‖⁻¹ • w‖ ≤ 1 / 2 ∧
        (‖y‖ * (1 - (1 / 2) / 2)) ^ 2 ≤ ‖w‖ ^ 2 := by
  obtain ⟨E⟩ := prop6_diagonalExistence (n := 1) (m := 1) (fun _ => (2 : ℂ))
    (α' := 1) (by norm_num) (fun _ => by norm_num) (by decide)
  change QubitBlockEncoding 1 1 (scalarMatrix (2 : ℂ)⁻¹) 1 0 at E
  rw [← inverse_scalarMatrix, ← sum_identity] at E
  refine ⟨E, ?_⟩
  simpa only [div_one] using
    postselected_solution_error_and_probability (n := 1) (m := 1) (1 : M) 1
      sum_identity_unit (EuclideanSpace.single 0 1) unit_rhs
      (α := 1) (δ := 0) (ε := 1 / 2) E (by norm_num) (by positivity)

example :
    ‖(1 + (1 : M)⁻¹ * 1)⁻¹‖ ≤ 13 * (2 : ℝ) * 1 := by
  exact contour_preconditioner_inverse_norm_le (J := Fin 2) (fun _ => (1 : M)) (fun _ => 1)
    (by norm_num) le_rfl (by simp) (fun _ => sum_identity_unit)
    (fun _ => by
      rw [sum_identity, inverse_scalarMatrix]
      apply norm_scalarMatrix_le <;> norm_num [norm_inv])
    (fun _ => norm_one_matrix.trans (by norm_num)) 0

/-- Coordinate projectors give two distinct trace-one density matrices. -/
private noncomputable def coordinateProjector (i : Fin 2) : M :=
  Matrix.diagonal fun j => if j = i then 1 else 0

/-- Each coordinate projector has trace norm one by positivity. -/
private theorem coordinateProjector_traceNorm (i : Fin 2) :
    Matrix.traceNorm (coordinateProjector i) = 1 := by
  have hp : (coordinateProjector i).PosSemidef := by
    rw [coordinateProjector, Matrix.posSemidef_diagonal_iff]
    intro j
    split <;> simp
  simpa [coordinateProjector] using congrArg Complex.re hp.traceNorm_eq_trace

example :
    ‖Matrix.trace ((1 : M) * (1 : M)⁻¹ * 1 * coordinateProjector 0) -
      Matrix.trace ((1 : M) * ((1 : M) + (1 : ℝ) • (1 : M))⁻¹ *
        1 * coordinateProjector 1)‖ ≤ 8 / 3 + 1 := by
  have hi : ‖(1 : M)‖ ≤ 1 := norm_one_matrix
  have hstate : Matrix.traceNorm (coordinateProjector 0 - coordinateProjector 1) ≤ 2 * 1 := by
    calc
      _ ≤ Matrix.traceNorm (coordinateProjector 0) + Matrix.traceNorm (-coordinateProjector 1) := by
        rw [sub_eq_add_neg]
        exact Matrix.traceNorm_add_le _ _
      _ = _ := by
        rw [Matrix.traceNorm_neg, coordinateProjector_traceNorm, coordinateProjector_traceNorm]
        norm_num
  have h := greens_function_error_le (1 : M) 1 1 (coordinateProjector 0)
    (coordinateProjector 1) (e := 1) (η := 1) (σ := 1) (ς := 1) (s := 1)
    (by norm_num) (by simp) (by simpa using sum_identity_unit)
    (by simp) (by
      rw [one_smul, sum_identity, inverse_scalarMatrix]
      apply norm_scalarMatrix_le <;> norm_num [norm_inv])
    (by simpa using hi.trans (by norm_num : (1 : ℝ) ≤ 4 / (3 * 1))) hi hi
    (coordinateProjector_traceNorm 1) hstate (by norm_num)
  simpa using h
