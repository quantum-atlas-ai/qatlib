/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.TruncatedSeries
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Transport on a finite time window

Use the first correction term of the adiabatic expansion on a compact
segment. Both endpoint corrections are retained, so a linear schedule
needs no smooth switching hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

variable {H : ℝ → (E →L[ℂ] E)}

/-- Conjugation by the evolution preserves the operator norm. -/
theorem conjugate_norm (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (τ s : ℝ) (F : E →L[ℂ] E) :
    ‖star (U H τ s) * F * U H τ s‖ = ‖F‖ := by
  have hu := unitary_U hc hh τ s
  rw [CStarRing.norm_mul_mem_unitary _ hu,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]

/-- If the forcing term of an operator equation is bounded along an interval,
the change in the Heisenberg frame is bounded by the length times that bound. -/
theorem frame_bound (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (τ : ℝ) {a b : ℝ} (hab : a ≤ b) {F G : ℝ → (E →L[ℂ] E)} {C : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt F
      (generator H τ t * F t - F t * generator H τ t + G t) t)
    (hb : ∀ t ∈ Icc a b, ‖G t‖ ≤ C) :
    ‖star (U H τ b) * F b * U H τ b - star (U H τ a) * F a * U H τ a‖ ≤
      C * (b-a) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t => star (U H τ t) * F t * U H τ t)
    (f' := fun t => star (U H τ t) * G t * U H τ t)
    ?_ ?_ b (right_mem_Icc.mpr hab)
  · intro t ht
    have h := frame_derivative hc hh τ t (hd t ht)
    rw [add_sub_cancel_left] at h
    exact h.hasDerivWithinAt
  · intro t ht
    rw [conjugate_norm hc hh]
    exact hb t (Ico_subset_Icc_self ht)

variable (A : Branch E)

/-- The first truncation differs from the actual spectral projector by a
single explicitly scaled correction at any time. -/
theorem first_error {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ‖A.truncation τ 1 t - A.P t‖ = τ⁻¹ * ‖A.B 1 t‖ := by
  simp [Branch.truncation, Finset.sum_range_succ,norm_smul,abs_of_pos hτ]

private theorem truncation_bound (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    {τ a D : ℝ} (hτ : 0 < τ) (ha : 0 < a) (he : EqOn A.H H (Icc 0 a))
    (hd : ∀ s ∈ Icc 0 a, ‖deriv (A.B 1) s‖ ≤ D) :
    ‖star (U H τ a) * A.truncation τ 1 a * U H τ a - A.truncation τ 1 0‖ ≤
      τ⁻¹ * D * a := by
  have h := frame_bound hc hh τ ha.le (F := A.truncation τ 1)
    (G := fun s => τ⁻¹ • deriv (A.B 1) s) (C := τ⁻¹ * D) (by
      intro t ht
      simpa only [pow_one,generator,he ht] using A.truncation_derivative hτ.ne' 1 t)
    (by
      intro t ht
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hτ)]
      exact mul_le_mul_of_nonneg_left (hd t ht) (by positivity))
  simpa only [initial hc,star_one,one_mul,mul_one,sub_zero] using h

/-- Along a segment following a uniformly isolated branch the true
evolution carries its initial projector to the final projector up to
an operator-norm error of order one over the runtime. -/
theorem transport_bound (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    {a : ℝ} (ha : 0 < a) (he : EqOn A.H H (Icc 0 a)) :
    ∃ C : ℝ, ∀ τ > 0, ‖star (U H τ a) * A.P a * U H τ a - A.P 0‖ ≤ τ⁻¹ * C := by
  have hd := (contDiff_infty_iff_deriv.mp (A.smooth_B 1)).2.continuous
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := a)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨‖A.B 1 a‖ + D*a + ‖A.B 1 0‖,fun τ hτ => ?_⟩
  let V := U H τ a
  have hm := truncation_bound A hc hh hτ ha he hD
  have hl : ‖star V * A.P a * V - star V * A.truncation τ 1 a * V‖ =
      τ⁻¹ * ‖A.B 1 a‖ := by
    rw [norm_sub_rev,← sub_mul,← mul_sub,conjugate_norm hc hh,first_error A hτ]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.truncation τ 1 0) _).trans ?_
  refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _
    (star V * A.truncation τ 1 a * V) _) (le_of_eq (first_error A hτ 0))).trans ?_
  rw [hl,mul_add,mul_add,← mul_assoc]
  exact add_le_add_left (add_le_add_right hm _) _

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
