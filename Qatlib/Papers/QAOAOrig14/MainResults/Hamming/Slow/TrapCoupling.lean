/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapBending
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A resolvent derivative formula that retains the ground coupling
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable (D : Data E) {s : ℝ}


/-- Excited component of the derivative of the ground projection. -/
def coupling (s : ℝ) := D.R s*D.B*D.P s

omit [Nontrivial E] in
/-- The conjugate block exchanges the ground and excited sides. -/
theorem coupling_star (s : ℝ) : star (coupling D s) = D.P s*D.B*D.R s := by
  have hp : IsSelfAdjoint (D.P s) := IsSelfAdjoint.cfc
  have hr : IsSelfAdjoint (D.R s) := IsSelfAdjoint.cfc
  rw [coupling,star_mul,star_mul,hr.star_eq,hp.star_eq,(velocity_self D).star_eq,mul_assoc]

omit [Nontrivial E] in
/-- Pointwise operator-norm estimate, used for only one factor in
a product so that the other factor retains its curvature control. -/
theorem coupling_bound (hs : s ∈ Icc (0:ℝ) 1) :
    ‖coupling D s‖ ≤ D.g⁻¹*‖D.B‖ := by
  have hi := D.isolated _ hs
  have hp : ‖D.P s‖ = 1 := hi.proj_norm
  rw [coupling]
  apply (norm_mul_le _ _).trans
  rw [hp,mul_one]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hi.reduced_le (norm_nonneg _))

/-- The full projection derivative is bounded by twice the actual
off-diagonal coupling. -/
theorem projection_speed (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖deriv D.P s‖ ≤ 2*‖coupling D s‖ := by
  rw [(D.derivative_P hs).deriv,← coupling_star]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_star,coupling,two_mul]

/-- The derivative of the spectrally shifted Hamiltonian. -/
theorem shift_derivative (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt D.Z (D.B-deriv (level D) s • (1 : E →L[ℂ] E)) s :=
  (D.slope s).sub (((level_smooth D hs).1.hasDerivAt).smul_const _)

/-- The reduced-inverse derivative times the input velocity on the
ground subspace can be estimated using a single excited component. -/
theorem coupling_derivative (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (coupling D)
      ((-deriv D.P s-D.R s*deriv D.Z s)*coupling D s -
        D.R s*deriv D.P s*D.B*D.P s + D.R s*D.B*deriv D.P s) s := by
  have hp := (D.derivative_P hs).differentiableAt.hasDerivAt
  have hr := (D.differentiable_R hs).hasDerivAt
  have hz := (shift_derivative D hs).differentiableAt.hasDerivAt
  have hh : (fun t => D.R t*D.Z t) =ᶠ[𝓝 s] fun t => 1-D.P t := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    exact (D.isolated _ ht).reduced_shift
  have he := (hr.fun_mul hz).unique ((hp.const_sub 1).congr_of_eventuallyEq hh)
  have ht : (fun t => D.R t*D.P t) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t hx
    exact (D.isolated _ hx).reduced_proj
  have hf := (hr.fun_mul hp).unique ((hasDerivAt_const s (0 : E →L[ℂ] E)).congr_of_eventuallyEq ht)
  have hi := D.isolated s ⟨hs.1.le,hs.2.le⟩
  have h₁ : deriv D.R s*D.Z s = -deriv D.P s-D.R s*deriv D.Z s :=
    eq_sub_of_add_eq he
  have h₂ : deriv D.R s*D.P s = -(D.R s*deriv D.P s) := eq_neg_of_add_eq_zero_left hf
  have h₃ : D.Z s*D.R s = 1-D.P s := hi.shift_reduced
  have h₄ : deriv D.R s = (-deriv D.P s-D.R s*deriv D.Z s)*D.R s-D.R s*deriv D.P s := by
    rw [← h₁,mul_assoc,h₃,mul_sub,mul_one,h₂]
    abel
  have hd := (hr.mul_const D.B).fun_mul hp
  convert hd using 1
  · rfl
  rw [h₄,coupling]
  noncomm_ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
