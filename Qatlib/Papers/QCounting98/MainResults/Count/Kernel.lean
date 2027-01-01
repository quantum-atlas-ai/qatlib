/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Mirror

@[expose] public section

/-!
# Negating a clock label conjugates the kernel of the opposite phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

variable {P : ℕ}

private theorem conjugate_phase (φ : ℝ) (m : Fin P) :
    (starRingEnd ℂ) (offGridPhase P φ m) = offGridPhase P (-φ) m := by
  simp only [offGridPhase, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, map_ofNat, map_natCast, Complex.ofReal_natCast, Complex.ofReal_neg]
  ring_nf

/-- Exact complex amplitude relation, not only an equality of squared magnitudes. -/
theorem kernel_conjugate (φ : ℝ) (z : Fin P) :
    qpeKernel P φ (mirror z) = (starRingEnd ℂ) (qpeKernel P (-φ) z) := by
  simp only [qpeKernel, ApplyGate, Matrix.mulVec, dotProduct, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← positive_entry, map_mul, conjugate_phase, neg_neg, conjTranspose_apply]
  have hs : QFTMatrix P z m = QFTMatrix P m z := by
    rw [qftMatrix_apply, qftMatrix_apply, mul_comm (z.val : ℤ)]
  rw [hs]
  change _ = star (star _) * _
  rw [star_star]

/-- A circular reflection takes either Fourier peak to the other. -/
theorem kernel_mirror (φ : ℝ) (z : Fin P) :
    ‖qpeKernel P φ (mirror z)‖ = ‖qpeKernel P (-φ) z‖ := by
  rw [kernel_conjugate, Complex.norm_conj]

private theorem endpoint_phase (m : Fin P) :
    offGridPhase P (1/2) m =
      (Real.sqrt (P : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ m.val := by
  rw [offGridPhase_apply, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The half-turn peak is invariant under the same reflection, including odd grids. -/
theorem kernel_half_mirror (z : Fin P) :
    ‖qpeKernel P (1/2) (mirror z)‖ = ‖qpeKernel P (1/2) z‖ := by
  have hp : offGridPhase P (-(1/2)) = offGridPhase P (1/2) := by
    funext m
    rw [← conjugate_phase, endpoint_phase]
    simp
  rw [kernel_mirror]
  simp only [qpeKernel, hp]

end Qatlib.Papers.QCounting98.MainResults.Count
