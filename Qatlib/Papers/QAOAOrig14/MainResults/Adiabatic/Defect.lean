/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Split

@[expose] public section

/-!
# Uniform error estimate for one time slice

Joint continuity of the derivative on the unit square turns its
cancellation at zero length into a uniform little-o bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

open NormedSpace

variable (A B : E →L[ℂ] E) (τ : ℝ)

private theorem small_rate {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) δ,
      ‖rate A B τ s t‖ ≤ ε := by
  let K := Icc (0 : ℝ) 1
  have hk : IsCompact (K ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous (rate_continuous A B τ).continuousOn) ε hε
  refine ⟨min d 1,by positivity,?_⟩
  rintro s hs t ⟨ht,hh⟩
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hh
  have hl := h (s,t) ⟨hs,ht,h₁.le⟩ (s,0) ⟨hs,le_rfl,zero_le_one⟩ (by
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg ht]
    exact max_lt hd h₀)
  simpa only [(defect_zero A B τ s).2,dist_zero_right] using hl.le

/-- For every target error per unit time there is a positive mesh
size ensuring this error rate on every slice of the unit interval. -/
theorem local_defect {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ h ∈ Icc (0 : ℝ) δ,
      ‖defect A B τ s h‖ ≤ ε * h := by
  obtain ⟨δ,hδ,hr⟩ := small_rate A B τ hε
  refine ⟨δ,hδ,?_⟩
  rintro s hs h ⟨hh,hd⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := h)
    (fun t _ => (defect_derivative A B τ s t).hasDerivWithinAt)
    (fun t ht => hr s hs t ⟨ht.1,ht.2.trans_le hd⟩) h (right_mem_Icc.mpr hh)
  simpa only [(defect_zero A B τ s).1,sub_zero] using he

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
