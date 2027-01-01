/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Frame

@[expose] public section

/-!
# Spectral residual transport

Propagate even an approximate initial eigenket. This permits consecutive
adiabatic segments with the same physical runtime parameter.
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

variable (A : Branch E)

/-- The error outside the selected eigenspace is controlled by the
incoming error and the operator difference in the moving frame. -/
theorem leakage (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    {x : E} (hx : ‖x‖ = 1) (τ a : ℝ) :
    ‖U H τ a x - A.P a (U H τ a x)‖ ≤
      ‖x - A.P 0 x‖ + ‖star (U H τ a) * A.P a * U H τ a - A.P 0‖ := by
  let V := U H τ a
  let D := star V * A.P a * V
  have hu : V ∈ unitary (E →L[ℂ] E) := unitary_U hc hh τ a
  have he : V * D = A.P a * V := by
    rw [show D = star V * A.P a * V from rfl,← mul_assoc,← mul_assoc,hu.2,one_mul]
  have hd : V (D x) = A.P a (V x) := DFunLike.congr_fun he x
  have hn := ContinuousLinearMap.norm_map_of_mem_unitary hu (x - D x)
  rw [map_sub,hd] at hn
  change ‖V x - A.P a (V x)‖ ≤ ‖x - A.P 0 x‖ + ‖D - A.P 0‖
  rw [hn]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.P 0 x) _).trans
    (add_le_add le_rfl ?_)
  rw [norm_sub_rev]
  simpa only [hx,mul_one] using! (D - A.P 0).le_opNorm x

/-- The norm of the residual at the far end of an isolated segment
vanishes as the runtime grows if it does so at the near end. -/
theorem residual_transport (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    {a : ℝ} (ha : 0 < a) (he : EqOn A.H H (Icc 0 a))
    {x : ℝ → E} (hx : ∀ τ, ‖x τ‖ = 1)
    (hr : Tendsto (fun τ => ‖shifted (A.H 0) (A.energy 0) (x τ)‖) atTop (𝓝 0)) :
    Tendsto (fun τ => ‖shifted (A.H a) (A.energy a) (U H τ a (x τ))‖) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := transport_bound A hc hh ha he
  let S := shifted (A.H a) (A.energy a)
  have hs (v : E) : S (A.P a v) = 0 := DFunLike.congr_fun (A.isolated a).shift_proj v
  have hi : Tendsto (fun τ : ℝ => τ⁻¹ * C) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const C
  have hl := ((hr.div_const A.gap).add hi).const_mul ‖S‖
  simp only [zero_div,zero_add,mul_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun τ hτ => ?_) hl
  let y := U H τ a (x τ)
  have hh₁ : ‖x τ - A.P 0 (x τ)‖ ≤ ‖shifted (A.H 0) (A.energy 0) (x τ)‖ / A.gap := by
    rw [le_div_iff₀ A.gap_pos,mul_comm]
    exact (A.isolated 0).gap_action (x τ)
  have hz : S y = S (y - A.P a y) := by rw [map_sub,hs,sub_zero]
  exact (congrArg norm hz).le.trans <| (S.le_opNorm _).trans <|
    mul_le_mul_of_nonneg_left ((leakage A hc hh (hx τ) τ a).trans
      (add_le_add hh₁ (hC τ hτ))) (norm_nonneg _)

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
