/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrating a moving observable through a spectral threshold
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Set Filter
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {a b L M : ℝ} {F : ℝ → V}

/-- A moving observable can be frozen separately at each time.
Charge its Lipschitz change and the derivative of the frozen curve
independently. The moving observable need not be differentiable. -/
theorem frozen_bound (hab : a ≤ b) (hf : ContinuousOn F (Icc a b))
    (h : ∀ x ∈ Ico a b, ∃ G : ℝ → V, ∃ v : V,
      HasDerivAt G v x ∧ ‖v‖ ≤ M ∧ G x = F x ∧
      ∀ z ∈ Icc a b, ‖F z-G z‖ ≤ L*‖z-x‖) :
    ‖F b-F a‖ ≤ (L+M)*(b-a) := by
  let f (z : ℝ) := ‖F z-F a‖
  let g (z : ℝ) := (L+M)*(z-a)
  have hf' : ContinuousOn f (Icc a b) := (hf.sub continuousOn_const).norm
  have hg : ContinuousOn g (Icc a b) := by unfold g;fun_prop
  have hd (x : ℝ) (_ : x ∈ Ico a b) : HasDerivWithinAt g (L+M) (Ici x) x := by
    simpa only [g,mul_one] using
      (((hasDerivAt_id' x).sub_const a).const_mul (L+M)).hasDerivWithinAt (s := Ici x)
  have hi : f a ≤ g a := by simp [f,g]
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B' := fun _ => L+M)
    hf' hi hg hd ?_ (right_mem_Icc.mpr hab)
  intro x hx r hr
  obtain ⟨G,v,hv,hm,he,hl⟩ := h x hx
  have hh : HasDerivWithinAt (fun z => G z-F a) v (Ici x) x :=
    (hv.sub_const _).hasDerivWithinAt
  have hu := hh.liminf_right_slope_norm_le (r := r-L) (by linarith)
  have ht : ∀ᶠ z in 𝓝[>] x, x < z ∧ z ∈ Icc a b := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hx.2)] with z h₁ h₂
    exact ⟨h₁,hx.1.trans h₁.le,h₂.le⟩
  apply (hu.and_eventually ht).mono
  rintro z ⟨hz,hxz,hz'⟩
  have hp := sub_pos.mpr hxz
  have hh' := hl z hz'
  rw [Real.norm_eq_abs,abs_of_pos hp] at hh'
  rw [← div_eq_inv_mul,div_lt_iff₀ hp,he] at hz
  rw [slope_def_field,div_lt_iff₀ hp]
  have hd' : ‖F z-F a‖ ≤ ‖F z-G z‖ + ‖G z-F a‖ := by
    simp only [← dist_eq_norm]
    exact dist_triangle _ _ _
  unfold f
  linarith only [hd',hz,hh']

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
