/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearPatch
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A first-order correction on the physical path

Its commutator with the Hamiltonian is the negative derivative
of the ground projection. Both endpoint corrections are retained
for the unsmoothed affine interpolation.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Filter Set
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

namespace Data
variable (D : Data E) {s t : ℝ}

/-- Off-diagonal correction formed from the actual reduced inverse
and the constant slope. -/
def X (s : ℝ) := D.R s*D.R s*D.B*D.P s-D.P s*D.B*D.R s*D.R s

/-- The correction is continuous up to both endpoints. -/
theorem continuous_X : ContinuousOn D.X (Icc (0:ℝ) 1) :=
  (((D.continuous_R.mul D.continuous_R).mul continuousOn_const).mul D.continuous_P).sub
    (((D.continuous_P.mul continuousOn_const).mul D.continuous_R).mul D.continuous_R)

omit [Nontrivial E] in
/-- The correction has norm controlled by two inverse powers of
the spectral gap. This estimate is used at both endpoints. -/
theorem bound_X (hs : s ∈ Icc (0:ℝ) 1) :
    ‖D.X s‖ ≤ 2*D.g⁻¹^2*‖D.B‖ := by
  have hg := D.positive
  have hp : ‖D.P s‖ = 1 := (D.isolated s hs).proj_norm
  have hr : ‖D.R s‖ ≤ D.g⁻¹ := (D.isolated s hs).reduced_le
  have h (A B C F : E →L[ℂ] E) :
      ‖A*B*C*F‖ ≤ ‖A‖*‖B‖*‖C‖*‖F‖ := by
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      (norm_nonneg _))
  rw [X]
  apply ((norm_sub_le _ _).trans (add_le_add (h _ _ _ _) (h _ _ _ _))).trans
  rw [hp]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2)
    (norm_nonneg D.B)]

omit [Nontrivial E] in
private theorem centered (hs : s ∈ Icc (0:ℝ) 1) :
    D.Z s*D.X s-D.X s*D.Z s = D.R s*D.B*D.P s+D.P s*D.B*D.R s := by
  have h := D.isolated s hs
  have h₁ : D.Z s*D.R s = 1-D.P s := h.shift_reduced
  have h₂ : D.R s*D.Z s = 1-D.P s := h.reduced_shift
  have h₃ : D.Z s*D.P s = 0 := h.shift_proj
  have h₄ : D.P s*D.Z s = 0 := h.proj_shift
  have h₅ : D.P s*D.R s = 0 := h.proj_reduced
  have h₆ : D.R s*D.P s = 0 := h.reduced_proj
  rw [X,mul_sub,sub_mul]
  simp only [← mul_assoc]
  rw [h₁,h₃,sub_mul,one_mul,h₅,sub_zero,zero_mul,zero_mul,zero_mul,sub_zero]
  simp only [mul_assoc]
  rw [h₄,h₂,mul_sub,mul_one,h₆]
  noncomm_ring

/-- Exact commutator identity for the derivative of the full
ground projection along the affine path. -/
theorem commutator (hs : s ∈ Ioo (0:ℝ) 1) :
    D.H s*D.X s-D.X s*D.H s = -deriv D.P s := by
  have h := D.centered ⟨hs.1.le,hs.2.le⟩
  unfold Z shifted at h
  rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    sub_sub_sub_cancel_right] at h
  rw [h,(D.derivative_P hs).deriv]
  noncomm_ring

end Data

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
