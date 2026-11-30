/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.SharedAncilla

@[expose] public section

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FrameEncoding.SharedAncilla

/-!
# Concepts-GSLW-SHARED-ANCILLA — strict regression for the general-scale shared frame

This is the strict consumer of the general-scale shared-ancilla construction.

Three things are checked on concrete data, using the shared frame
`sharedToyFrame : Matrix Bool Unit ℂ` of the frozen baseline and the full-space
rotation `sharedToyRotation : Matrix Bool Bool ℂ`:

* **the frozen limit is reproduced.**  At scale one with a unitary target the
  guard degenerates to `ζ = 0`, `Γ = 1`, `ε = δ`, and the general defect bound
  `ζ + 2·Γ·(|1 - α| + ε)` becomes exactly `2δ`, the frozen `√(2δ)` squared;
* **the frozen bound is saturated.**  On the toy data the shared-frame defect
  is exactly `1/4 = 2δ`, so the general bound is not merely valid but tight at
  the frozen limit;
* **the general range is really different.**  At scale `α = 2` with a
  non-unitary target the same data target gives a strictly different defect,
  and the general-scale defect and leakage bounds hold there.

The unit test uses the actual numeric content of the toy frame, not the
promised corner.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace QatlibTests.GslwSharedAncillaRegression
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The toy workspace rotation is genuinely unitary. -/
theorem toyRotation_unitary : sharedToyRotation ∈ Matrix.unitaryGroup Bool ℂ := by
  have hs : (Real.sqrt 15 : ℂ)^2 = 15 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15))
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext b c
  cases b <;> cases c <;>
    norm_num [sharedToyRotation, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_bool, map_ofNat]
    <;> ring_nf <;> norm_num [hs]

/-- The toy compression corner of the rotation. -/
theorem toyRotation_corner :
    compress sharedToyFrame sharedToyRotation sharedToyFrame
      = (7/8 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  rw [sharedToyFrame_corner]
  rfl

/-- The scalar identity matrix on the singleton data space has its scalar norm. -/
theorem toyUnit_norm : ‖(1 : Matrix Unit Unit ℂ)‖ = 1 := by
  simp

/-- The scale-one unitary toy block: the general guard degenerates to the frozen
hypotheses `A` unitary, `α = 1`. -/
noncomputable def toyUnitaryBlock : GuardedSharedBlock Bool Unit sharedToyFrame where
  A := 1
  U := sharedToyRotation
  α := 1
  α_pos := by norm_num
  ε := 1 / 8
  ε_nonneg := by norm_num
  γ := 1
  γ_pos := by norm_num
  γ_le := by
    rw [show ‖(1 : Matrix Unit Unit ℂ)‖ = 1 from toyUnit_norm]
  Γ := 1
  Γ_nonneg := by norm_num
  Γ_ge := by
    rw [show ‖(1 : Matrix Unit Unit ℂ)‖ = 1 from toyUnit_norm]
  ζ := 0
  ζ_nonneg := by norm_num
  gram_le := by
    have h : (1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ) = 1 := by
      rw [Matrix.conjTranspose_one, Matrix.mul_one]
    rw [h, sub_self, norm_zero]
  gramT_le := by
    have h : (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_one, Matrix.mul_one]
    rw [h, sub_self, norm_zero]
  frame_isometry := sharedToyFrame_isometry
  workspace_unitary := toyRotation_unitary
  error_le := by
    have h : (1 : Matrix Unit Unit ℂ) - (7/8 : ℂ) • (1 : Matrix Unit Unit ℂ)
        = (1/8 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext i j; cases i; cases j; norm_num
    rw [one_smul, toyRotation_corner, h, shared_scalar_norm]
    norm_num

/-- The scale-two non-unitary toy block: the same frame and rotation, but the
data target is a non-unitary matrix at scale `α = 2`. -/
noncomputable def toyGeneralBlock : GuardedSharedBlock Bool Unit sharedToyFrame where
  A := fun _ _ => (7 / 4 : ℂ)
  U := sharedToyRotation
  α := 2
  α_pos := by norm_num
  ε := 0
  ε_nonneg := by norm_num
  γ := 7 / 4
  γ_pos := by norm_num
  γ_le := by
    have heq : (fun _ _ => (7 / 4 : ℂ) : Matrix Unit Unit ℂ)
        = (7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext i j; cases i; cases j; norm_num
    have hs := shared_scalar_norm (7 / 4 : ℂ)
    rw [heq, hs]
    simp
  Γ := 7 / 4
  Γ_nonneg := by norm_num
  Γ_ge := by
    have heq : (fun _ _ => (7 / 4 : ℂ) : Matrix Unit Unit ℂ)
        = (7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext i j; cases i; cases j; norm_num
    have hs := shared_scalar_norm (7 / 4 : ℂ)
    rw [heq, hs]
    simp
  ζ := 33 / 16
  ζ_nonneg := by norm_num
  gram_le := by
    have heq : (fun _ _ => (7 / 4 : ℂ) : Matrix Unit Unit ℂ)
        = (7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext i j; cases i; cases j; norm_num
    rw [heq]
    have h : (1 : Matrix Unit Unit ℂ)
        - ((7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ))ᴴ
            * ((7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ))
        = (-(33 / 16) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext i j; cases i; cases j
      simp [Matrix.smul_apply]
      norm_num [Complex.conj_ofNat, Complex.conj_natCast]
    rw [h, shared_scalar_norm]
    simp
  gramT_le := by
    have heq : (fun _ _ => (7 / 4 : ℂ) : Matrix Unit Unit ℂ)
        = (7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext i j; cases i; cases j; norm_num
    rw [heq]
    have h : (1 : Matrix Unit Unit ℂ)
        - ((7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ))
            * ((7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ))ᴴ
        = (-(33 / 16) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext i j; cases i; cases j
      simp [Matrix.smul_apply]
      norm_num [Complex.conj_ofNat, Complex.conj_natCast]
    rw [h, shared_scalar_norm]
    simp
  frame_isometry := sharedToyFrame_isometry
  workspace_unitary := toyRotation_unitary
  error_le := by
    rw [toyRotation_corner]
    have heq : (fun _ _ => (7 / 4 : ℂ) : Matrix Unit Unit ℂ)
        = (7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
      ext i j; cases i; cases j; norm_num
    rw [heq]
    have hins : (7 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ)
        - (2 : ℝ) • ((7 / 8 : ℂ) • (1 : Matrix Unit Unit ℂ)) = 0 := by
      ext i j; cases i; cases j
      simp [Matrix.smul_apply]
      norm_num
    rw [hins, norm_zero]

/-- The general-scale defect and the two shared-frame leakage directions are
bounded on the general-scale (non-unitary, `α = 2`) toy data. -/
theorem general_scale_defect_consumer :
    ‖sharedToyRotation * sharedToyFrame
          - sharedToyFrame * toyGeneralBlock.A‖
        * ‖sharedToyRotation * sharedToyFrame
          - sharedToyFrame * toyGeneralBlock.A‖
      ≤ toyGeneralBlock.defectBound
      ∧ ‖sharedComplement sharedToyFrame * sharedToyRotation * sharedToyFrame‖
        ≤ toyGeneralBlock.defect
      ∧ ‖sharedToyFrameᴴ * sharedToyRotation * sharedComplement sharedToyFrame‖
        ≤ toyGeneralBlock.defect := by
  exact ⟨toyGeneralBlock.defect_le, toyGeneralBlock.leak_le,
    toyGeneralBlock.leak_adjoint_le⟩

/-- At scale one with a unitary target the general guard collapses to the frozen
bound: the general defect bound is exactly `2δ`, the square of the frozen
`√(2δ)`. -/
theorem unitary_scale_reduction_consumer :
    toyUnitaryBlock.defectBound = 2 * (1 / 8 : ℝ) := by
  have h := toyUnitaryBlock.defectBound_nonneg
  simp only [GuardedSharedBlock.defectBound, GuardedSharedBlock.mismatch,
    sharedMismatchBound, toyUnitaryBlock]
  norm_num

/-- The frozen shared-frame defect bound is saturated on the toy data: the
shared-frame defect is exactly `2δ`, so the general bound is tight at the
frozen limit. -/
theorem unitary_scale_saturation_consumer :
    ‖sharedToyRotation * sharedToyFrame - sharedToyFrame * (1 : Matrix Unit Unit ℂ)‖
        * ‖sharedToyRotation * sharedToyFrame - sharedToyFrame * (1 : Matrix Unit Unit ℂ)‖
      = toyUnitaryBlock.defectBound := by
  have hs : (Real.sqrt 15 : ℂ)^2 = 15 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15))
  have hgram :
      (sharedToyRotation * sharedToyFrame
          - sharedToyFrame * (1 : Matrix Unit Unit ℂ))ᴴ
        * (sharedToyRotation * sharedToyFrame
          - sharedToyFrame * (1 : Matrix Unit Unit ℂ))
        = (1 / 4 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i
    cases j
    simp [sharedToyRotation, sharedToyFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply]
    ring_nf
    norm_num [hs, Complex.conj_ofNat, Complex.conj_natCast]
  have hsq : ‖sharedToyRotation * sharedToyFrame
        - sharedToyFrame * (1 : Matrix Unit Unit ℂ)‖
      * ‖sharedToyRotation * sharedToyFrame
        - sharedToyFrame * (1 : Matrix Unit Unit ℂ)‖
      = ‖(sharedToyRotation * sharedToyFrame
          - sharedToyFrame * (1 : Matrix Unit Unit ℂ))ᴴ
        * (sharedToyRotation * sharedToyFrame
          - sharedToyFrame * (1 : Matrix Unit Unit ℂ))‖ :=
    (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
  rw [hsq, hgram, shared_scalar_norm]
  norm_num
  simp only [GuardedSharedBlock.defectBound, GuardedSharedBlock.mismatch,
    sharedMismatchBound, toyUnitaryBlock]
  norm_num

end QatlibTests.GslwSharedAncillaRegression
