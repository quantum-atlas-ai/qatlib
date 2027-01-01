/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearDifference
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Local use of a smooth spectral branch

For each interior time a bump gives a global parameter map into
the unit interval, equal to the identity locally. This permits
reuse of the spectral-branch derivative from SwitchAdiab12 while
leaving the affine Schrödinger equation unchanged.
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

private theorem window (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ f =ᶠ[𝓝 s] id := by
  let r := min s (1-s)
  have hr : 0 < r := lt_min hs.1 (sub_pos.mpr hs.2)
  let b : ContDiffBump s := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (x : ℝ) := s+b x*(x-s)
  refine ⟨f,contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro x
    by_cases h : r ≤ dist x s
    · rw [show f x = s by simp [f,b.zero_of_le_dist h]]
      exact ⟨hs.1.le,hs.2.le⟩
    have hh := lt_of_not_ge h
    rw [Real.dist_eq,abs_lt] at hh
    have hx : x ∈ Icc (0:ℝ) 1 := by
      constructor <;> linarith [hh.1,hh.2,show r ≤ s from min_le_left _ _,
        show r ≤ 1-s from min_le_right _ _]
    have hb := b.nonneg' x
    have hu : b x ≤ 1 := b.le_one
    unfold f
    constructor
    · linarith only [mul_nonneg hb hx.1,mul_nonneg (sub_nonneg.mpr hu) hs.1.le]
    · linarith only [mul_nonneg hb (sub_nonneg.mpr hx.2),
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs.2.le)]
  · filter_upwards [b.eventuallyEq_one] with x hx
    change b x=1 at hx
    simp [f,hx]

/-- A smooth spectral branch agrees on a neighborhood of any
interior parameter. The auxiliary time map is used only to prove
regularity at that parameter. -/
theorem patch (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ A : Branch E, A.H =ᶠ[𝓝 s] D.H ∧ A.P =ᶠ[𝓝 s] D.P ∧ A.R =ᶠ[𝓝 s] D.R := by
  obtain ⟨f,hf,hi,he⟩ := window hs
  let H := D.H ∘ f
  have hh : ContDiff ℝ ∞ H := D.smooth.comp hf
  have hu (t : ℝ) : Isolated (H t) (groundEnergy (H t)) D.g :=
    D.isolated _ (hi t)
  have hc : Continuous (fun t => groundEnergy (H t)) := by
    apply continuousOn_univ.mp
    exact ground_continuousOn hh.continuous.continuousOn (fun t _ => hu t)
      (fun t _ _ hx => (ground_isLeast (hu t).hermitian).2 hx)
  let A : Branch E := ⟨H,fun t => groundEnergy (H t),D.g,hh,hc,hu⟩
  refine ⟨A,?_,?_,?_⟩ <;> filter_upwards [he] with x hx <;>
    simp only [A,Branch.P,Branch.R,P,R,H,Function.comp_apply,hx,id_eq]

/-- The actual projection derivative for the affine path,
without a hypothesis on its derivatives at the endpoints. -/
theorem derivative_P (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt D.P (-(D.R s*D.B*D.P s)-D.P s*D.B*D.R s) s := by
  obtain ⟨A,ha,hp,hr⟩ := D.patch hs
  have hh : deriv A.H s = D.B := ha.deriv_eq.trans (D.slope s).deriv
  have h := A.projection_derivative s
  rw [hh,hp.eq_of_nhds,hr.eq_of_nhds] at h
  exact h.congr_of_eventuallyEq hp.symm

/-- The actual reduced inverse is differentiable at interior times. -/
theorem differentiable_R (hs : s ∈ Ioo (0:ℝ) 1) : DifferentiableAt ℝ D.R s := by
  obtain ⟨A,_,_,hr⟩ := D.patch hs
  exact ((A.smooth_R.differentiable (by simp)) s).congr_of_eventuallyEq hr.symm

end Data

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
