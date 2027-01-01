/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dimension-independent estimate of the first correction derivative

The reduced inverse and the ground projection are differentiated
only at interior points, using their uniform two-time bounds.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Filter Set
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {s : ℝ} {F G : ℝ → (E →L[ℂ] E)} {a b c d : ℝ}

private def Bounds (F : ℝ → (E →L[ℂ] E)) (s a b : ℝ) :=
  DifferentiableAt ℝ F s ∧ ‖F s‖ ≤ a ∧ ‖deriv F s‖ ≤ b

private theorem Bounds.mul (h : Bounds F s a b) (k : Bounds G s c d) :
    Bounds (fun t => F t*G t) s (a*c) (b*c+a*d) := by
  have he := h.1.hasDerivAt.fun_mul k.1.hasDerivAt
  have ha := (norm_nonneg _).trans h.2.1
  have hb := (norm_nonneg _).trans h.2.2
  refine ⟨he.differentiableAt,
    (norm_mul_le _ _).trans (mul_le_mul h.2.1 k.2.1 (norm_nonneg _) ha),?_⟩
  rw [he.deriv]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul h.2.2 k.2.1 (norm_nonneg _) hb))
    ((norm_mul_le _ _).trans (mul_le_mul h.2.1 k.2.2 (norm_nonneg _) ha)))

omit [CompleteSpace E] in
private theorem Bounds.sub (h : Bounds F s a b) (k : Bounds G s c d) :
    Bounds (fun t => F t-G t) s (a+c) (b+d) := by
  have he := h.1.hasDerivAt.sub k.1.hasDerivAt
  refine ⟨he.differentiableAt,(norm_sub_le _ _).trans (add_le_add h.2.1 k.2.1),?_⟩
  change ‖deriv (F-G) s‖ ≤ b+d
  rw [he.deriv]
  exact (norm_sub_le _ _).trans (add_le_add h.2.2 k.2.2)

namespace Data
variable [Nontrivial E] (D : Data E)

/-- The derivative of the correction costs three inverse powers
of the gap and two powers of the Hamiltonian velocity. -/
theorem derivative_X (hs : s ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ D.X s ∧ ‖deriv D.X s‖ ≤ 48*D.g⁻¹^3*‖D.B‖^2 := by
  have hg := D.positive
  have ht : Icc (0:ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hx : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hp : Bounds D.P s 1 (4*D.g⁻¹*‖D.B‖) := by
    refine ⟨(D.derivative_P hs).differentiableAt,(D.isolated s hx).proj_norm.le,
      norm_deriv_le_of_lip' (by positivity) ?_⟩
    filter_upwards [ht] with t ht
    exact D.projection_change ht hx
  have hr : Bounds D.R s D.g⁻¹ (10*D.g⁻¹^2*‖D.B‖) := by
    refine ⟨D.differentiable_R hs,(D.isolated s hx).reduced_le,
      norm_deriv_le_of_lip' (by positivity) ?_⟩
    filter_upwards [ht] with t ht
    exact D.inverse_change ht hx
  have hb : Bounds (fun _ => D.B) s ‖D.B‖ 0 :=
    ⟨differentiableAt_const _,le_rfl,by simp⟩
  have h := (((hr.mul hr).mul hb).mul hp).sub (((hp.mul hb).mul hr).mul hr)
  exact ⟨h.1,h.2.2.trans_eq (by ring)⟩

end Data

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
