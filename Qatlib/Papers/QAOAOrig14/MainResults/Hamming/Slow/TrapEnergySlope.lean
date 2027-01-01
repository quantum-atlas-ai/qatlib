/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual affine ground-energy derivatives and the compressed velocity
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


/-- Actual bottom of the auxiliary affine spectrum. -/
def level (s : ℝ) := groundEnergy (D.H s)

omit [Nontrivial E] in
private theorem branch_eq {A : Branch E} (hs : s ∈ Ioo (0:ℝ) 1)
    (hh : A.H =ᶠ[𝓝 s] D.H) (hp : A.P =ᶠ[𝓝 s] D.P) :
    A.energy =ᶠ[𝓝 s] level D := by
  filter_upwards [hh,hp,Icc_mem_nhds hs.1 hs.2] with t ht he hx
  have hi := D.isolated t hx
  have h₁ : A.H t*A.P t = A.energy t • A.P t := (A.isolated t).mul_proj
  have h₂ : D.H t*D.P t = level D t • D.P t := hi.mul_proj
  rw [ht,he] at h₁
  have h₀ : D.P t ≠ 0 := norm_ne_zero_iff.mp
    (show ‖D.P t‖ ≠ 0 by rw [show ‖D.P t‖ = 1 from hi.proj_norm];exact one_ne_zero)
  exact smul_left_injective ℝ h₀ (h₁.symm.trans h₂)

/-- The ground energy and its derivative are differentiable on
the interior, even without a rank-one assumption. -/
theorem level_smooth (hs : s ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (level D) s ∧ DifferentiableAt ℝ (deriv (level D)) s := by
  obtain ⟨A,hh,hp,_⟩ := D.patch hs
  have h := branch_eq D hs hh hp
  refine ⟨(A.differentiable_energy s).congr_of_eventuallyEq h.symm,?_⟩
  have hv := (((contDiff_infty_iff_deriv.mp A.smooth_energy).2.differentiable (by simp)) s)
  exact hv.congr_of_eventuallyEq h.symm.deriv

omit [Nontrivial E] in
/-- The constant slope of the entire Hamiltonian is self-adjoint. -/
theorem velocity_self : IsSelfAdjoint D.B := by
  have h := (D.self 1).sub (D.self 0)
  simpa using h

/-- Derivative of the ground energy for the affine path. The whole
compression of the slope is scalar on the isolated ground space. -/
theorem hellmann (hs : s ∈ Ioo (0:ℝ) 1) :
    D.P s*D.B*D.P s = deriv (level D) s • D.P s := by
  have hi := D.isolated s ⟨hs.1.le,hs.2.le⟩
  have ht : (fun t => D.H t*D.P t) =ᶠ[𝓝 s] fun t => level D t • D.P t := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    exact (D.isolated _ ht).mul_proj
  have hp := (D.derivative_P hs).differentiableAt.hasDerivAt
  have hh := ((D.slope s).fun_mul hp).unique
    ((((level_smooth D hs).1.hasDerivAt).smul hp).congr_of_eventuallyEq ht)
  have hx : D.P s*D.H s = level D s • D.P s := hi.proj_mul
  have hz : D.P s*D.P s = D.P s := hi.idempotent
  have h := congrArg (fun z => D.P s*z) hh
  simp only [mul_add,mul_smul_comm,← mul_assoc,hx,hz,smul_mul_assoc] at h
  exact add_right_cancel (h.trans (add_comm _ _))

/-- The energy speed cannot exceed the velocity norm. -/
theorem level_slope (hs : s ∈ Ioo (0:ℝ) 1) : |deriv (level D) s| ≤ ‖D.B‖ := by
  have h : ‖D.P s‖ = 1 := (D.isolated _ ⟨hs.1.le,hs.2.le⟩).proj_norm
  have hl := (norm_mul_le (D.P s*D.B) (D.P s)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  rwa [hellmann D hs,norm_smul,Real.norm_eq_abs,h,mul_one,one_mul,mul_one] at hl

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
