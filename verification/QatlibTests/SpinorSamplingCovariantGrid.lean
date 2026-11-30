/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SpinorSampling.Model.SpinorReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Periodic spinor readout and loss checks

A four-site cycle with nonzero phase current and a transverse derivative checks both
squared terms of the covariant loss and the finite readout probabilities.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.ReceivedStats.SignedCollisionStatistics
open scoped BigOperators

noncomputable section

/-- Four distinct unit spinors, with nonzero overlaps across the cyclic seam. -/
private def samples (x : Fin 4) : Spinor :=
  WithLp.toLp 2 fun b : Bool =>
    if b then ![0, 4 / 5, (4 / 5) * Complex.I, -(4 / 5)] x
    else ![1, (3 / 5) * Complex.I, 3 / 5, -(3 / 5) * Complex.I] x

/-- Each sample has Euclidean norm one. -/
private theorem samples_unit (x : Fin 4) : ‖samples x‖ = 1 := by
  have h : ‖samples x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    fin_cases x <;> norm_num [samples, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  nlinarith [norm_nonneg (samples x)]

/-- The locally normalized field on the four-site cycle. -/
private def wave : UnitSpinorField (Fin 4) := ⟨samples, samples_unit⟩

/-- The forward translation of the four-site cycle. -/
private def shift : Fin 4 ≃ Fin 4 := Equiv.addRight 1

/-- At site zero the two neighbors straddle the periodic seam. -/
private theorem shift_values : shift 0 = 1 ∧ shift.symm 0 = 3 := by decide

/-- The mixed current readout at site zero has nonzero signed mean. -/
private theorem central_value : centralCurrentMean wave shift 0 = 3 / 5 := by
  rw [centralCurrentMean, shift_values.1, shift_values.2]
  norm_num [current_eq_coordinates, wave, samples, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im]

/-- The positive current outcome has joint probability `1/5`, which differs from the
unbiased mass `1/8`. -/
example : (currentRecordLaw wave shift).prob (0, false) = 1 / 5 := by
  rw [current_record_prob]
  norm_num [signedRecordWeight, recordSign, central_value]

/-- The source's second Hopf coordinate retains its negative sign for a non-real spinor. -/
example : hopfSpin (samples 2) 1 = -24 / 25 := by
  norm_num [hopfSpin, samples, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

/-- The corresponding positive Pauli-Y outcome has joint probability `49/200`. -/
example : (spinRecordLaw wave 1).prob (2, false) = 49 / 200 := by
  rw [spin_record_prob]
  norm_num [signedRecordWeight, recordSign, readoutSpin, hopfSpin, wave, samples,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

/-- The computational-basis spin probabilities at a single site sum to `1/4`. -/
example : (∑ b : Bool, ‖encodedField wave (2, b)‖ ^ 2) = 1 / 4 := by
  simpa using encoded_field_site_mass wave 2

/-- Both the velocity mismatch and the transverse regularizer contribute to the normalized
loss with nonzero target and physical scale. -/
example : physicalResidual 2 1 1 (wave.value 0) (stencil shift 1 wave.value 0) / 2 ^ 2 = 13 / 20 := by
  have hn : ‖stencil shift 1 wave.value 0‖ ^ 2 = 1 := by
    rw [stencil, shift_values.1, shift_values.2, EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    norm_num [wave, samples, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im]
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im]
  rw [stencil_residual_eq_record_mean _ _ _ _ _ _ (by norm_num) (by norm_num), central_value, hn]
  norm_num

/-- Replacing the cyclic stencil by the zero derivative has loss error at most four with
unit spacing and regularization weight. The stencil attains its norm bound at site zero. -/
example : |averagedLoss wave (fun (_ : Fin 1) x => stencil shift 1 wave.value x) 1 (fun _ _ => 0) -
    averagedLoss wave (fun (_ : Fin 1) _ => 0) 1 (fun _ _ => 0)| ≤ 4 := by
  let v : Fin 1 → Fin 4 → Spinor := fun _ x => stencil shift 1 wave.value x
  let w : Fin 1 → Fin 4 → Spinor := fun _ _ => 0
  have hv (j : Fin 1) (x : Fin 4) : ‖v j x‖ ≤ 1 := by
    simpa [v] using norm_stencil_le_inv 1 (by norm_num) wave shift x
  have h := averaged_loss_derivative_error wave v w 1 1 0 1 (fun _ _ => 0)
    (by norm_num) (by norm_num) hv (by simp [w]) (by simp)
    (by simpa [w] using hv)
  norm_num [v, w] at h
  exact h

/-- Swapping the local basis is an isometric preparation. -/
private def swapSpin : Spinor ≃ₗᵢ[ℂ] Spinor :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap false true)

/-- Swapping the occupied basis vector changes its density, and the trace-norm error is
controlled by the operator-norm distance from the identity preparation. -/
example : spinDensity (swapSpin (samples 0)) ≠ spinDensity (samples 0) ∧
    (spinDensity (swapSpin (samples 0)) - spinDensity (samples 0)).traceNorm ≤
      2 * ‖swapSpin.toLinearIsometry.toContinuousLinearMap -
        (LinearIsometry.id : Spinor →ₗᵢ[ℂ] Spinor).toContinuousLinearMap‖ := by
  refine ⟨?_, trace_norm_preparation_error swapSpin.toLinearIsometry LinearIsometry.id
    (samples 0) (samples_unit 0)⟩
  intro h
  have hentry := congrArg (fun A : Matrix Bool Bool ℂ => A false false) h
  norm_num [spinDensity, Matrix.vecMulVec, swapSpin, samples, Pi.star_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply] at hentry

#print axioms current_eq_coordinates
#print axioms hopf_spin_norm_sq
#print axioms horizontal_norm_sq
#print axioms averaged_loss_eq_physical
#print axioms averaged_loss_derivative_error
#print axioms norm_stencil_le_inv
#print axioms stencil_current_eq_mean_div
#print axioms stencil_residual_eq_record_mean
#print axioms encoded_field_site_mass
#print axioms norm_encoded_field
#print axioms current_record_prob
#print axioms spin_record_prob
#print axioms trace_norm_preparation_error
