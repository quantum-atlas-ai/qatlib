/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LayerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A strictly positive first-order finite-size correction in dimension three

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- There are only six possible axial exceptions on the first shell. -/
theorem cubicLayer_first : -56 ≤ ∑ m ∈ integerShell 3 0, cubicLayer m := by
  let s := integerShell 3 0
  let a := s ∩ axialModes 3
  have ha : a ⊆ s := inter_subset_left
  have hs : (#s:ℝ) = 26 := by
    have h := integerShell_card 3 0
    norm_num at h
    exact h
  have hc : (#a:ℝ) ≤ 6 := by
    have h := (card_le_card (show a ⊆ axialModes 3 from inter_subset_right)).trans
      (axialModes_card 3)
    exact_mod_cast h
  have h1 : ∑ _m ∈ a, (-6:ℝ) ≤ ∑ m ∈ a, cubicLayer m := by
    refine sum_le_sum fun m hm => cubicLayer_axis ?_
    have hh := (mem_sdiff.mp (ha hm)).2
    simpa only [integerCube_zero,mem_singleton] using hh
  have h2 : ∑ _m ∈ s \ a, (-1:ℝ) ≤ ∑ m ∈ s \ a, cubicLayer m := by
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hm
    exact cubicLayer_off_axis hx (fun he => hy (mem_inter.mpr ⟨hx,he⟩))
  rw [sum_const,nsmul_eq_mul] at h1
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset ha,Nat.cast_sub (card_le_card ha)] at h2
  rw [← sum_sdiff (f:=cubicLayer) ha]
  linarith

theorem cubicLayer_cube : 16 ≤ ∑ m ∈ integerCube 3 1, cubicLayer m := by
  have h := cubicLayer_first
  rw [integerShell,sum_sdiff_eq_sub (integerCube_mono (Nat.le_succ _)),integerCube_zero,
    sum_singleton] at h
  norm_num at h
  linarith [cubicLayer_zero]

/-- All layers after the first are nonnegative. Hence the origin and the
first shell already yield a strict lower bound on the full series. -/
theorem cubicCorrection_lower : 1 / (8 * π^2) ≤ cubicCorrection := by
  have hh : ∀ m : Frequency 3, gridLimit m = cubicLayer m / (4*π^2) := fun _ => rfl
  have ht := (gridLimit_summable (d:=3) le_rfl).sum_le_tsum (integerCube 3 1)
    fun m hm => by
      rw [hh]
      exact div_nonneg (cubicLayer_nonneg hm) (by positivity)
  simp_rw [hh,← sum_div] at ht
  rw [cubicCorrection]
  simp_rw [hh]
  apply le_trans _ (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ)≤32))
  apply le_trans _ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right cubicLayer_cube (by positivity)) (by norm_num : (0:ℝ)≤32))
  exact le_of_eq (by field_simp;ring)

theorem cubicCorrection_pos : 0 < cubicCorrection :=
  lt_of_lt_of_le (by positivity) cubicCorrection_lower

/-- The error made by replacing the first moment by the integral is not
little-o of the detuning scale. -/
theorem cubicOffset_not_zero : ¬ Tendsto cubicOffset atTop (𝓝 0) := by
  intro h
  exact cubicCorrection_pos.ne' (tendsto_nhds_unique cubicOffset_limit h)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
