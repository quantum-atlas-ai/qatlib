/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two disjoint real input packets at opposite continuity cells
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- The second packet has center −1 and the same compression. -/
def partner (hd : 0 < δ) := translation 2 (localPacket hd)

/-- The second packet has the same width. -/
theorem partner_zero (hd : 0 < δ) (hx : δ/300 ≤ |x+1|) : partner hd x = 0 := by
  rw [partner,translation_eval]
  exact packet_zero hd (by rwa [show x+2-1=x+1 by ring])

/-- The two centers have the same detector value under reflection.
Both packets lie strictly inside a continuity interval. -/
theorem partner_mem (hd : 0 < δ) (hb : δ ≤ 1) : partner hd ∈ domain δ := by
  intro x hx
  have he : detector δ (-x) = 0 := by simpa only [detector,cell,bowl,neg_sq] using hx
  have hl : δ/300 < |x+1| := by
    have h := lt_of_not_ge (fun hh => no_reset hd hb hh he)
    rw [show -x-1=-(x+1) by ring,abs_neg] at h
    linarith
  have h : Continuous (fun y : ℝ => |y+1|) := by fun_prop
  filter_upwards [h.continuousAt.eventually (Ioi_mem_nhds hl)] with y hy
  exact partner_zero hd (le_of_lt hy)

/-- The second packet is real-valued as well. -/
theorem partner_real (hd : 0 < δ) (x : ℝ) : (partner hd x).im = 0 := real_packet hd (x+2)

/-- Each of the two peaks has norm one. -/
theorem partner_norm (hd : 0 < δ) : ‖partner hd‖ = 1 := by
  rw [partner,LinearIsometryEquiv.norm_map,packet_norm]

/-- The packets have disjoint supports with a fixed open gap. -/
theorem separate (hd : 0 < δ) (hb : δ ≤ 1) (x : ℝ) :
    (∀ᶠ y in 𝓝 x, localPacket hd y = 0) ∨ (∀ᶠ y in 𝓝 x, partner hd y = 0) := by
  rcases le_total x 0 with hx|hx
  · left
    filter_upwards [Iio_mem_nhds (by linarith : x < 1/2)] with y hy
    have hy' : y < 1/2 := hy
    exact packet_zero hd (by linarith [neg_le_abs (y-1)])
  right
  filter_upwards [Ioi_mem_nhds (by linarith : -(1/2) < x)] with y hy
  have hy' : -(1/2) < y := hy
  exact partner_zero hd (by linarith [le_abs_self (y+1)])

/-- A nonzero two-peak state in the common domain before
normalization. The relative target phase can be observed even
if an arbitrary constant phase correction is free. -/
def both (hd : 0 < δ) (hb : δ ≤ 1) : Test δ :=
  start hd hb + ⟨_,partner_mem hd hb⟩

/-- The physical packet of the two-peak input. -/
theorem both_eval (hd : 0 < δ) (hb : δ ≤ 1) :
    (both hd hb).val = localPacket hd + partner hd := rfl

/-- Norm bounds independent of the compression parameter. -/
theorem both_norm (hd : 0 < δ) (hb : δ ≤ 1) : 1 ≤ ‖(both hd hb).val‖ ∧ ‖(both hd hb).val‖ ≤ 2 := by
  rw [both_eval]
  refine ⟨(packet_norm hd).symm.trans_le (Packet.mono fun x => ?_),?_⟩
  · rw [add_eval]
    rcases separate hd hb x with h|h
    · rw [h.self_of_nhds,norm_zero]
      exact norm_nonneg _
    rw [h.self_of_nhds,add_zero]
  exact (norm_add_le _ _).trans (by rw [partner_norm,packet_norm];norm_num)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
