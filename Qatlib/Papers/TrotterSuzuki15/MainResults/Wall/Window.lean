/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A normalized input in the central phase cell
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- The central interval used for every physical input is
strictly inside one continuity cell of the gauge. -/
theorem no_reset (hd : 0 < δ) (hb : δ ≤ 1) (hx : |x-1| ≤ δ/8) : detector δ x ≠ 0 := by
  have hp : |x+1| ≤ 3 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh : |bowl x/δ| < 1/2 := by
    rw [bowl,show x^2-1 = (x-1)*(x+1) by ring,abs_div,abs_div,abs_mul,abs_of_pos hd,
      abs_of_pos (by norm_num : (0:ℝ) < 2),div_lt_iff₀ hd]
    linarith [mul_le_mul hx hp (abs_nonneg _) (by positivity)]
  intro he
  obtain ⟨k,hk⟩ := reset.mp he
  unfold cell at hk
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  have h₁ : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have h₂ : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  omega

/-- The packet is compressed about x=1, where the target
evolution acquires a large imaginary component. -/
def localPacket (hd : 0 < δ) := translation (-1) (compress hd input)

/-- Real values are preserved by compression and by shifting. -/
theorem real_packet (hd : 0 < δ) (x : ℝ) : (localPacket hd x).im = 0 := by
  simp only [localPacket,translation_eval,compress,real_eval,pull_apply,Complex.mul_im,
    Complex.ofReal_im,input_real,mul_zero,zero_mul,add_zero]

/-- Each input has unit Hilbert norm. -/
theorem packet_norm (hd : 0 < δ) : ‖localPacket hd‖ = 1 := by
  rw [localPacket,LinearIsometryEquiv.norm_map,compress_norm,input_norm]

/-- The support width is at most δ/300. -/
theorem packet_zero (hd : 0 < δ) (hx : δ/300 ≤ |x-1|) : localPacket hd x = 0 := by
  have he : seed.rOut ≤ dist (δ⁻¹*(x+ -1)) 0 := by
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hd),← sub_eq_add_neg,
      inv_mul_eq_div,le_div_iff₀ hd]
    change 1/300*δ ≤ _
    linarith
  rw [localPacket,translation_eval,compress,real_eval,pull_apply,input,real_eval,cutoff_eval,
    seed.zero_of_le_dist he,Complex.ofReal_zero,mul_zero,mul_zero]

/-- Every packet, at its own scale, is a common-domain input. -/
theorem packet_mem (hd : 0 < δ) (hb : δ ≤ 1) : localPacket hd ∈ domain δ := by
  intro x hx
  have hl : δ/300 < |x-1| := by
    have h := lt_of_not_ge (fun hh => no_reset hd hb hh hx)
    linarith
  have h : Continuous (fun y : ℝ => |y-1|) := by fun_prop
  filter_upwards [h.continuousAt.eventually (Ioi_mem_nhds hl)] with y hy
  exact packet_zero hd (le_of_lt hy)

/-- The normalized specified input as a common-domain vector. -/
def start (hd : 0 < δ) (hb : δ ≤ 1) : Test δ := ⟨localPacket hd,packet_mem hd hb⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
