/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Residual

@[expose] public section

/-!
# The normalized clock and conjugate amplitudes after conditioning on a data label
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N : ℕ}

/-- The clock factor of `measured` after a computational-basis outcome. -/
def post (P : ℕ) (U : Preparation N) (F : Fin N → Bool) (x : Fin N) :=
  ApplyGate (QFTMatrix P) ((sqrt (weight P U F x) : ℂ)⁻¹ • wave P U F x)

theorem factor (U : Preparation N) (F : Fin N → Bool) (x : Fin N) :
    measured P U F x = TensorState (post P U F x) (Ket x) := by
  rw [measured, branch, applyGate_tensorGate, applyGate_one]
  rfl

theorem norm_post (hP : 0 < P) (U : Preparation N) (F : Fin N → Bool) (x : Fin N)
    (hw : 0 < weight P U F x) : Normalized (post P U F x) := by
  apply normalized_applyGate (qftMatrix_unitary hP)
  unfold Normalized
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hw.le]
  exact inv_mul_cancel₀ hw.ne'

/-- Conditional clock error as a Born probability, retaining neither the
measured data label nor its normalization factor twice. -/
theorem post_error (U : Preparation N) (F : Fin N → Bool) (f : ℝ) (x : Fin N) :
    MeasureProb (post P U F x) (outside P f) = loss P U F f x / weight P U F x := by
  rw [← residual_sq, residual, sum_normSq_collapse, factor,
    measureProb_tensorState_left (normalized_ket _)]

private theorem fourier_conj (z m : Fin P) :
    (starRingEnd ℂ) (QFTMatrix P z m) = QFTMatrix P (mirror z) m := by
  rw [positive_entry z m, conjTranspose_apply]
  change (starRingEnd ℂ) ((starRingEnd ℂ) _) = _
  rw [starRingEnd_self_apply, qftMatrix_apply, qftMatrix_apply, mul_comm (m.val : ℤ)]

/-- Real data slices give equal measured norms at reflected raw labels. -/
theorem conjugate (U : Preparation N) (F : Fin N → Bool)
    (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card)
    (x : Fin N) (z : Fin P) :
    (starRingEnd ℂ) (post P U F x z) = post P U F x (mirror z) := by
  have hm (m : Fin P) : (starRingEnd ℂ) (wave P U F x m) = wave P U F x m := by
    rw [profile U F ht hp]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  simp only [post, ApplyGate, Matrix.mulVec, dotProduct, map_sum, map_mul, fourier_conj,
    Pi.smul_apply, smul_eq_mul, map_inv₀, Complex.conj_ofReal, hm]

end Qatlib.Papers.QCounting98.MainResults.Conditional
