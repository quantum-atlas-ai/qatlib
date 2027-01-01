/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.OffGridQPE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The phase state, its normalization and the two Fourier identities
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Fourier

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {M : ℕ}


/-- All entries of a real phase state have equal Born mass. -/
theorem component_mass (M : ℕ) (ω : ℝ) (y : Fin M) :
    ‖offGridPhase M ω y‖ ^ 2 = (M:ℝ)⁻¹ := by
  rw [offGridPhase_apply,norm_mul,mul_pow,Complex.norm_exp]
  have he : (2 * (pi:ℂ) * Complex.I * ((y.val:ℝ) * ω)).re = 0 := by
    simp [Complex.mul_re]
  rw [he,Real.exp_zero,one_pow,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    inv_pow,sq_abs,Real.sq_sqrt (by positivity)]

/-- Definition 8 gives a normalized state for every positive register size,
with no integrality or grid assumption on the phase. -/
theorem phase_state (hM : 0 < M) (ω : ℝ) :
    Normalized (offGridPhase M ω) ∧
    ∀ y : Fin M, offGridPhase M ω y =
      (sqrt (M:ℝ):ℂ)⁻¹ * Complex.exp (2 * pi * Complex.I * ((y.val:ℝ)*ω)) := by
  refine ⟨?_,offGridPhase_apply M ω⟩
  simp only [Normalized,component_mass,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hM.ne' : (M:ℝ) ≠ 0)

theorem phase_at_grid (j : Fin M) :
    offGridPhase M ((j.val:ℝ)/M) = PhaseState M j.val := by
  funext y
  rw [offGridPhase_apply,phaseState_apply,primRoot_zpow_eq_exp]
  congr 1
  congr 1
  push_cast
  ring

/-- Equation (13) on each basis vector and exact inversion on the grid. -/
theorem fourier_grid (hM : 0 < M) (j : Fin M) :
    QFTMatrix M ∈ Matrix.unitaryGroup (Fin M) ℂ ∧
    ApplyGate (QFTMatrix M) (Ket j) = offGridPhase M ((j.val:ℝ)/M) ∧
    ApplyGate (QFTMatrix M)ᴴ (offGridPhase M ((j.val:ℝ)/M)) = Ket j := by
  rw [phase_at_grid]
  refine ⟨qftMatrix_unitary hM,?_,qftMatrix_conjTranspose_mulVec_phaseState hM j⟩
  funext y
  rw [applyGate_eq_mulVec_ket,qftMatrix_apply,phaseState_apply,mul_comm (y.val:ℤ)]

end Qatlib.Papers.AmpEstBrass00.MainResults.Fourier
