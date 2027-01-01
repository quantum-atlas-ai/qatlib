/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.MixedFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Localized support under short signed pulses
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount
open DomainFlow.Gauge
variable {f g : Packet}

/-- Width-controlled packet support near the two peak centers. -/
def Localized (δ : ℝ) (f : Packet) :=
  ∀ x, f x ≠ 0 → |x-1| ≤ δ/300 ∨ |x+1| ≤ δ/300

/-- A larger window which still has a margin to every phase reset. -/
def Buffered (δ : ℝ) (f : Packet) :=
  ∀ x, f x ≠ 0 → |x-1| ≤ δ/12 ∨ |x+1| ≤ δ/12

/-- At all target times the packet support stays in its
original pair of narrow windows. -/
theorem peak_windows (hd : 0 < δ) (hb : δ ≤ 1) (s : ℝ) :
    Localized δ (orbit (initial hd hb) s).val := by
  intro x hx
  by_contra! h
  change evolve id contDiff_id s (initial hd hb).val x ≠ 0 at hx
  rw [evolve_eval,initial_eq,complex_eval,both_eval,add_eval,packet_zero hd h.1.le,
    partner_zero hd h.2.le,add_zero,mul_zero,mul_zero] at hx
  exact hx rfl

/-- A short translation, even combined with other multipliers,
stays in the larger pair of windows. -/
theorem buffered_shift (hd : 0 < δ) (h : Localized δ f) (ht : |t| ≤ δ/16)
    (hg : ∀ x, g x ≠ 0 → f (x+t) ≠ 0) : Buffered δ g := by
  intro x hx
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  rcases h _ (hg x hx) with h₁|h₂
  · obtain ⟨hl,hr⟩ := abs_le.mp h₁
    exact .inl (abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨hl,hr⟩ := abs_le.mp h₂
  exact .inr (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- Every buffered packet belongs to the common test domain. -/
theorem buffered_mem (hd : 0 < δ) (hb : δ ≤ 1) (h : Buffered δ f) :
    f ∈ domain δ := by
  intro x hx
  have hi : detector δ (-x) = 0 := by simpa only [detector,cell,bowl,neg_sq] using hx
  have hl : δ/12 < |x-1| := by
    have := lt_of_not_ge (fun hh => no_reset hd hb hh hx)
    linarith
  have hr : δ/12 < |x+1| := by
    have hv := lt_of_not_ge (fun hh => no_reset hd hb hh hi)
    rw [show -x-1=-(x+1) by ring,abs_neg] at hv
    linarith
  have h₁ : Continuous (fun y : ℝ => |y-1|) := by fun_prop
  have h₂ : Continuous (fun y : ℝ => |y+1|) := by fun_prop
  filter_upwards [h₁.continuousAt.eventually (Ioi_mem_nhds hl),
    h₂.continuousAt.eventually (Ioi_mem_nhds hr)] with y hy hy'
  by_contra hg
  exact (h y hg).elim (not_le_of_gt hy) (not_le_of_gt hy')

/-- Inside the right-hand window the wrapped gauge agrees
with the quadratic phase without a constant offset. -/
theorem saw_right (hd : 0 < δ) (hb : δ ≤ 1) (hx : |x-1| ≤ δ/12) :
    saw δ x = bowl x := by
  have hp : |x+1| ≤ 3 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh : |bowl x/δ| < 1/2 := by
    rw [bowl,show x^2-1 = (x-1)*(x+1) by ring,abs_div,abs_div,abs_mul,abs_of_pos hd,
      abs_of_pos (by norm_num : (0:ℝ) < 2),div_lt_iff₀ hd]
    linarith [mul_le_mul hx hp (abs_nonneg _) (by positivity)]
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  have he : ⌊cell δ x⌋ = 0 := Int.floor_eq_zero_iff.mpr
    (by unfold cell; exact ⟨by linarith,by linarith⟩)
  rw [saw,he,Int.cast_zero,mul_zero,sub_zero]

/-- Both support components meet the same exact gauge law. -/
theorem saw_on_support (hd : 0 < δ) (hb : δ ≤ 1) (h : Buffered δ f) (hx : f x ≠ 0) :
    saw δ x = bowl x := by
  rcases h x hx with h₁|h₂
  · exact saw_right hd hb h₁
  have hh := saw_right hd hb (x := -x) (by rwa [show -x-1=-(x+1) by ring,abs_neg])
  simpa only [saw,cell,bowl,neg_sq] using hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
