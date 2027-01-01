/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapEnergySlope
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A second-order identity on the whole ground space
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


/-- Negative half of the energy curvature. -/
def bending (s : ℝ) := -deriv (deriv (level D)) s/2

omit [Nontrivial E] [CompleteSpace E] in
private theorem compress (P R B : E →L[ℂ] E)
    (hi : P*P=P) (hr : P*R=0) (hl : R*P=0) (e d : ℝ)
    (he : (-(R*B*P)-P*B*R)*B*P + P*B*(-(R*B*P)-P*B*R) =
      e • (-(R*B*P)-P*B*R) + d • P) :
    P*B*R*B*P = (-d/2:ℝ) • P := by
  let V := -(R*B*P)-P*B*R
  have h₁ : P*V = -(P*B*R) := by
    simp only [V,mul_sub,mul_neg,← mul_assoc,hr,zero_mul,neg_zero,hi,zero_sub]
  have h₂ : V*P = -(R*B*P) := by
    simp only [V,sub_mul,neg_mul,mul_assoc,hl,mul_zero,hi,sub_zero]
  have h₃ : P*V*P = 0 := by rw [h₁,neg_mul,mul_assoc,hl,mul_zero,neg_zero]
  have h₄ : P*(V*B*P)*P = -(P*B*R*B*P) := by
    rw [← mul_assoc,← mul_assoc,h₁,neg_mul,neg_mul,neg_mul,mul_assoc _ P P,hi]
  have h₅ : P*(P*B*V)*P = -(P*B*R*B*P) := by
    rw [← mul_assoc,← mul_assoc,hi,mul_assoc _ V,h₂,mul_neg]
    simp only [mul_assoc]
  change V*B*P+P*B*V = e • V + d • P at he
  have hh := congrArg (fun A => P*A*P) he
  rw [mul_add,add_mul,h₄,h₅,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,h₃,smul_zero,zero_add,mul_smul_comm,hi,smul_mul_assoc,hi] at hh
  rw [show (-d/2:ℝ) • P = (-1/2:ℝ) • (d • P) by module,← hh]
  module

/-- The compressed second-order coupling is exactly the negative
half-curvature of the ground energy. This identity uses only
the affine interpolation and the isolated ground subspace. -/
theorem bending_eq (hs : s ∈ Ioo (0:ℝ) 1) :
    D.P s*D.B*D.R s*D.B*D.P s = bending D s • D.P s := by
  have hi := D.isolated _ (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.le⟩)
  have hp := D.derivative_P hs
  have hv := ((hp.mul_const D.B).fun_mul hp)
  have hu := ((level_smooth D hs).2.hasDerivAt.smul hp)
  have he : (fun t => D.P t*D.B*D.P t) =ᶠ[𝓝 s]
      fun t => deriv (level D) t • D.P t := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hellmann D ht
  have hh := hv.unique (hu.congr_of_eventuallyEq he)
  exact compress (D.P s) (D.R s) D.B hi.idempotent hi.proj_reduced hi.reduced_proj
    (deriv (level D) s) (deriv (deriv (level D)) s) hh

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
