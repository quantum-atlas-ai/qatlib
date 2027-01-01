/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.TwoPeaks
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A phase-insensitive separation from every translation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- Ideal relative rotation of the two peaks after discarding
their common phase. -/
def contrast (hd : 0 < δ) := Complex.I • localPacket hd + partner hd

/-- Translation preserves the reality of both packets. -/
theorem shifted_real (hd : 0 < δ) (hb : δ ≤ 1) (s x : ℝ) :
    (translation s (both hd hb).val x).im = 0 := by
  rw [translation_eval,both_eval,add_eval,Complex.add_im,real_packet,partner_real,add_zero]

/-- A uniformly nonzero gap between the ideal relative rotation
and every translation, even allowing a free global phase. -/
theorem ideal_gap (hd : 0 < δ) (hb : δ ≤ 1) (c : ℂ) (hc : ‖c‖ = 1) (s : ℝ) :
    1/2 ≤ ‖c • contrast hd - translation s (both hd hb).val‖ := by
  let z := c • contrast hd - translation s (both hd hb).val
  have hh (x : ℝ) : (z x).im =
      c.re * (localPacket hd x).re + c.im * (partner hd x).re := by
    simp only [z,sub_eval,complex_eval,Complex.sub_im,shifted_real,contrast,add_eval,
      Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,Complex.I_re,Complex.I_im,
      real_packet,partner_real]
    ring
  have hr : |c.re| ≤ ‖z‖ := by
    refine imaginary_bound _ _ _ (packet_norm hd) (real_packet hd) ?_
    intro x hx
    have h := (separate hd hb x).resolve_left (fun h => hx h.self_of_nhds)
    rw [hh,h.self_of_nhds,Complex.zero_re,mul_zero,add_zero]
  have hi : |c.im| ≤ ‖z‖ := by
    refine imaginary_bound _ _ _ (partner_norm hd) (partner_real hd) ?_
    intro x hx
    have h := (separate hd hb x).resolve_right (fun h => hx h.self_of_nhds)
    rw [hh,h.self_of_nhds,Complex.zero_re,mul_zero,zero_add]
  have hsum : 1 ≤ |c.re| + |c.im| := by
    simpa only [Complex.re_add_im,Complex.norm_real,Real.norm_eq_abs,
      norm_mul,Complex.norm_I,mul_one,hc] using norm_add_le (c.re : ℂ) ((c.im : ℂ)*Complex.I)
  change 1/2 ≤ ‖z‖
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
