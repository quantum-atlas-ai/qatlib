/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exponentially short interval of ground-state change

On a linear interpolation, the final-cost expectation can be
compared at neighboring ground states using low-energy trials at the
center. No derivative of a ground eigenvector and no asymptotic
estimate of a tunneling action is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Real Matrix Coherent Tunneling
variable {n : ℕ} {s d : ℝ} {x y v : Fin (n+1) → ℝ}

/-- The true scale of the interval used below is positive and at most
an explicit exponential. -/
theorem width_bounds (hn : 10000 ≤ n) :
    0 < width n ∧ width n ≤ exp (-(n:ℝ)/8160102) := by
  have hp : rate ≤ exp (-1/80001) := by
    unfold rate
    linarith only [add_one_le_exp (-1/80001)]
  have hh : n ≤ 102*(n/100) := by omega
  have hx : (n:ℝ) ≤ 102*((n/100:ℕ):ℝ) := by exact_mod_cast hh
  refine ⟨pow_pos rate_bounds.1 _,(pow_le_pow_left₀ rate_bounds.1.le hp _).trans ?_⟩
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [hx]

private theorem linear (x : Fin (n+1) → ℝ) (s t : ℝ) :
    (1-s)*energy x t = (1-t)*energy x s + (t-s)*problem x := by
  rw [affine,affine]
  ring

private theorem comparison (hs : s ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hv : Ground (symH 3 n s) v) (hx : Ground (symH 3 n t) x)
    {z : Fin (n+1) → ℝ} (hz : ∑ i, (z i)^2 = 1)
    (he : energy z s ≤ energy v s+32*d^2) :
    (t-s)*(problem x-problem z) ≤ 32*d^2 := by
  have h := mul_le_mul_of_nonneg_left (energy_min hx hz) (sub_nonneg.mpr hs)
  rw [linear x s t,linear z s t] at h
  have h₁ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (energy_min hv hx.1) (sub_nonneg.mpr ht.2)
  linarith only [h,h₁,h₂,mul_nonneg ht.1 (sq_nonneg d)]

private theorem change_bound (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ha : s-d ∈ Set.Icc (0:ℝ) 1) (hb : s+d ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < d) (hd : d ≤ 1/10000)
    (hv : Ground (symH 3 n s) v) (hx : Ground (symH 3 n (s-d)) x)
    (hy : Ground (symH 3 n (s+d)) y)
    (hn : ∑ i, (left v i)^2 = 1) (hm : ∑ i, (right v i)^2 = 1)
    (hl : energy (left v) s ≤ energy v s+32*d^2)
    (hr : energy (right v) s ≤ energy v s+32*d^2)
    (hc : problem (left v) ≤ 5/4) (hf : 33/25 ≤ problem (right v)) :
    3/50 ≤ problem x-problem y := by
  have hx' := comparison hs.2 ha hv hx hm hr
  have hy' := comparison hs.2 hb hv hy hn hl
  apply le_of_mul_le_mul_left _ hp
  linarith only [hx',hy',mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_left hf hp.le,mul_le_mul_of_nonneg_left hd hp.le,hp]

/-- Finite q = 3 ground-state change. Every choice of normalized
ground vectors at the two ends differs in expectation of the scaled
cost by at least 3/50. Both ends lie on the physical path. -/
theorem rapid_change (hn : 1000000 ≤ n) (hd : width n ≤ 1/10000) :
    ∃ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 ∧ b ∈ Set.Icc (0:ℝ) 1 ∧ b-a = 2*width n ∧
      ∀ x y, Ground (symH 3 n a) x → Ground (symH 3 n b) y →
        3/50 ≤ problem x-problem y := by
  obtain ⟨s,hs,h⟩ := balanced (q := 3) le_rfl (by omega : 10000 ≤ n)
  obtain ⟨u,hu,he,hb,_⟩ := h.resolve_left
    (symmetric_positive_at le_rfl (by omega : 3 ≤ n) hs.2).ne'
  have hp := (width_bounds (by omega : 10000 ≤ n)).1
  have hsmall : 32*width n^2 ≤ 1/1000 := by linarith [pow_le_pow_left₀ hp.le hd 2]
  obtain ⟨hl,hr⟩ := split_low hn hs hu he hb
  obtain ⟨hx,hy⟩ := split_norm hu.1 hb
  have ht := trials hn hs hu
  obtain ⟨hs₀,hc⟩ := low_left hn hs ht hx
    (fun i hi => by simp [left,not_le.mpr hi]) (hl.trans (by linarith only [hsmall]))
  obtain ⟨hs₁,hf⟩ := high_right hn hs ht hy
    (fun i hi => by simp [right,hi]) (hr.trans (by linarith only [hsmall]))
  have ha : s-width n ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  have hz : s+width n ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith
  exact ⟨s-width n,s+width n,ha,hz,by ring,
    fun _ _ h₁ h₂ => change_bound hs ha hz hp hd hu h₁ h₂ hx hy hl hr hc hf⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
