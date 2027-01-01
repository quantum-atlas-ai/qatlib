/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Speed
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.TwoPeaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized two-peak input and its exact derivative scale
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- No derivative cancellation occurs on the disjoint supports. -/
theorem both_cost (hd : 0 < δ) (hb : δ ≤ 1) :
    speed/δ ≤ ‖diff (both hd hb).val‖ ∧ ‖diff (both hd hb).val‖ ≤ 2*speed/δ := by
  rw [both_eval,map_add]
  refine ⟨(speed_packet hd).symm.trans_le (Packet.mono fun x => ?_),?_⟩
  · rw [add_eval]
    have hd₀ (f : Packet) (h : ∀ᶠ y in 𝓝 x, f y = 0) : diff f x = 0 :=
      (f.derivative x).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq h)
    rcases separate hd hb x with h|h
    · rw [hd₀ _ h,norm_zero]
      exact norm_nonneg _
    rw [hd₀ _ h,add_zero]
  refine (norm_add_le _ _).trans ?_
  rw [partner,shifted_cost,speed_packet]
  exact le_of_eq (by ring)

/-- The normalized input on both peaks. -/
def initial (hd : 0 < δ) (hb : δ ≤ 1) : Test δ :=
  ((‖(both hd hb).val‖:ℂ)⁻¹) • both hd hb

/-- The value after applying the real normalization factor. -/
theorem initial_eq (hd : 0 < δ) (hb : δ ≤ 1) :
    (initial hd hb).val = ((‖(both hd hb).val‖:ℂ)⁻¹) • (both hd hb).val := rfl

/-- The initial state has physical norm one. -/
theorem initial_norm (hd : 0 < δ) (hb : δ ≤ 1) : ‖(initial hd hb).val‖ = 1 := by
  have hn := zero_lt_one.trans_le (both_norm hd hb).1
  rw [initial_eq,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,
    inv_mul_cancel₀ hn.ne']

/-- Two-sided initial derivative cost on the normalized input. -/
theorem derivative_cost (hd : 0 < δ) (hb : δ ≤ 1) :
    speed/(2*δ) ≤ ‖diff (initial hd hb).val‖ ∧ ‖diff (initial hd hb).val‖ ≤ 2*speed/δ := by
  obtain ⟨h₁,h₂⟩ := both_norm hd hb
  have hn := zero_lt_one.trans_le h₁
  have hs := speed_pos
  rw [initial_eq,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,
    inv_mul_eq_div]
  obtain ⟨ha,hb'⟩ := both_cost hd hb
  refine ⟨(le_div_iff₀ hn).mpr ?_,(div_le_iff₀ hn).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      ((le_of_eq (by field_simp : speed/(2*δ)*2 = speed/δ)).trans ha)
  exact hb'.trans (le_mul_of_one_le_right (by positivity) h₁)

/-- The packet is confined to coordinates of absolute value at most two. -/
theorem initial_window (hd : 0 < δ) (hb : δ ≤ 1) (x : ℝ)
    (h : (initial hd hb).val x ≠ 0) : |x| ≤ 2 := by
  by_contra! hx
  have h₁ := abs_sub_abs_le_abs_sub x 1
  have h₂ := abs_sub_abs_le_abs_sub x (-1)
  rw [abs_one] at h₁
  rw [abs_neg,abs_one,sub_neg_eq_add] at h₂
  apply h
  rw [initial_eq,both_eval,complex_eval,add_eval,packet_zero hd (by linarith),
    partner_zero hd (by linarith),add_zero,mul_zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
