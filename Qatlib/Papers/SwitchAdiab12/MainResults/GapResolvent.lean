/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralPoint

@[expose] public section

/-!
# The resolvent on and away from the gap circle

The sign convention of [ElgartHagedorn2012SwitchAdiab, (II.3)] is
(H − z)⁻¹. We use the complex continuous functional calculus to recover
both inverse identities and the exact value in (III.4) from the gap.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The source resolvent with the convention (H − zI)⁻¹. Ring inversion
agrees with ordinary inversion whenever z lies off the spectrum. -/
def sourceResolvent (H : (E →L[ℂ] E)) (z : ℂ) : (E →L[ℂ] E) :=
  Ring.inverse (H - z • (1 : (E →L[ℂ] E)))

variable {H : (E →L[ℂ] E)} {z : ℂ} {d e g : ℝ}

private theorem complex_distance (h : IsSelfAdjoint H)
    (hd : ∀ x ∈ spectrum ℝ H, d ≤ ‖(x : ℂ) - z‖) :
    ∀ x ∈ spectrum ℂ H, d ≤ ‖x - z‖ := by
  rw [← h.spectrumRestricts.algebraMap_image]
  rintro _ ⟨x, hx, rfl⟩
  exact hd x hx

omit [CompleteSpace E] in
private theorem reciprocal_continuous (hd : 0 < d)
    (hb : ∀ x ∈ spectrum ℂ H, d ≤ ‖x - z‖) :
    ContinuousOn (fun x : ℂ => (x - z)⁻¹) (spectrum ℂ H) := by
  refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
  exact fun x hx => norm_pos_iff.mp (hd.trans_le (hb x hx))

private theorem as_cfc (h : IsSelfAdjoint H) (hd : 0 < d)
    (hb : ∀ x ∈ spectrum ℂ H, d ≤ ‖x - z‖) :
    sourceResolvent H z = cfc (fun x : ℂ => (x - z)⁻¹) H ∧
      IsUnit (H - z • (1 : (E →L[ℂ] E))) := by
  let F := fun x : ℂ => x - z
  let G := fun x : ℂ => (x - z)⁻¹
  have hF : ContinuousOn F (spectrum ℂ H) := by unfold F; fun_prop
  have hG : ContinuousOn G (spectrum ℂ H) := reciprocal_continuous hd hb
  have he : cfc F H = H - z • (1 : (E →L[ℂ] E)) := by
    unfold F
    rw [cfc_sub (fun x : ℂ => x) (fun _ => z) H, cfc_id' ℂ H h.isStarNormal,
      cfc_const z H h.isStarNormal, Algebra.algebraMap_eq_smul_one]
  have ht : cfc F H * cfc G H = 1 := by
    rw [← cfc_mul F G H hF hG, ← cfc_const_one ℂ H h.isStarNormal]
    exact cfc_congr fun x hx => mul_inv_cancel₀ (norm_pos_iff.mp (hd.trans_le (hb x hx)))
  have ht' : cfc G H * cfc F H = 1 := (cfc_commute_cfc G F H).eq.trans ht
  let u : (E →L[ℂ] E)ˣ := ⟨cfc F H, cfc G H, ht, ht'⟩
  unfold sourceResolvent
  rw [← he]
  exact ⟨Ring.inverse_unit u, u.isUnit⟩

/-- A distance d above zero from every real spectral value gives both resolvent
inverse identities and an operator norm bound 1/d at the complex parameter z. -/
theorem resolvent_of_distance (h : IsSelfAdjoint H) (hd : 0 < d)
    (hb : ∀ x ∈ spectrum ℝ H, d ≤ ‖(x : ℂ) - z‖) :
    (H - z • (1 : (E →L[ℂ] E))) * sourceResolvent H z = 1 ∧
    sourceResolvent H z * (H - z • (1 : (E →L[ℂ] E))) = 1 ∧ ‖sourceResolvent H z‖ ≤ d⁻¹ := by
  have hc := complex_distance h hb
  obtain ⟨he, hu⟩ := as_cfc h hd hc
  refine ⟨Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu, ?_⟩
  rw [he]
  refine norm_cfc_le (by positivity) fun x hx => ?_
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hd (hc x hx)

namespace Isolated

private theorem on_circle (h : Isolated H e g) (hz : ‖z - (e : ℂ)‖ = g / 2) :
    ∀ x ∈ spectrum ℝ H, g / 2 ≤ ‖(x : ℂ) - z‖ := by
  intro x hx
  by_cases he : x = e
  · rw [he, norm_sub_rev, hz]
  have hs := h.separated x hx he
  have ht := norm_add_le ((x : ℂ) - z) (z - (e : ℂ))
  rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hz] at ht
  linarith

/-- On the circle of radius g/2 around the isolated energy, the source
resolvent exists with operator norm exactly 2/g as in (III.4). -/
theorem circle_resolvent (h : Isolated H e g) (hz : ‖z - (e : ℂ)‖ = g / 2) :
    (H - z • (1 : (E →L[ℂ] E))) * sourceResolvent H z = 1 ∧
    sourceResolvent H z * (H - z • (1 : (E →L[ℂ] E))) = 1 ∧ ‖sourceResolvent H z‖ = 2 / g := by
  have hd := half_pos h.positive
  have hb := h.on_circle hz
  obtain ⟨hl, hr, hu⟩ := resolvent_of_distance h.hermitian hd hb
  refine ⟨hl, hr, le_antisymm ?_ ?_⟩
  · simpa only [inv_div] using hu
  have hc := complex_distance h.hermitian hb
  have hmem : (e : ℂ) ∈ spectrum ℂ H := (spectrum.algebraMap_mem_iff ℂ).mpr h.mem
  have hh := norm_apply_le_norm_cfc _ H hmem (reciprocal_continuous hd hc)
    h.hermitian.isStarNormal
  rw [norm_inv, norm_sub_rev, hz, inv_div] at hh
  rw [(as_cfc h.hermitian hd hc).1]
  exact hh

end Isolated

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
