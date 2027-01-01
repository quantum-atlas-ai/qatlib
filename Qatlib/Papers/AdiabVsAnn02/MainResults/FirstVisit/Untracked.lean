/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Remaining
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# First visits with no tracking assumption

A cutoff near infinite temperature separates a prefix in which the root
marginal is controlled from a suffix in which activation is rare. The
prefix itself has small visit probability by the warm crossing estimate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

open Filter
open scoped Topology

/-- Split a prescribed cooling list at any chosen rate, with either
the prefix or the suffix allowed to be empty. -/
theorem separate (b : ℝ) (l : List (Trial n)) (hc : Cooling l) :
    ∃ p r, l = p ++ r ∧ Cooling p ∧
      (∀ c ∈ p, b ≤ c.bath.rate) ∧ (∀ c ∈ r, c.bath.rate ≤ b) := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp [Cooling],by simp,by simp⟩
  | cons c l ih =>
    have ht := List.pairwise_cons.mp hc
    rcases le_total c.bath.rate b with h|h
    · refine ⟨[],c::l,rfl,by simp [Cooling],by simp,?_⟩
      exact List.forall_mem_cons.mpr ⟨h,fun d hd => (ht.1 d hd).trans h⟩
    obtain ⟨p,r,rfl,_,hp,hr⟩ := ih ht.2
    have hg : Cooling ((c::p) ++ r) := hc
    exact ⟨c::p,r,rfl,(List.pairwise_append.mp hg).1,List.forall_mem_cons.mpr ⟨h,hp⟩,hr⟩

/-- Error above the root probability endpoint for t prescribed proposals. -/
def remainder (s n : ℕ) (a b : ℝ) (t : ℕ) :=
  cost n t + t * (slow b ^ n + 3 * loss s n a b)

/-- An arbitrary prescribed schedule is subject to the root marginal
bound even without any tracking premise or any intermediate bath. -/
theorem untracked {s t : ℕ} {a b : ℝ} (h : Chosen s a b) (hs : 1 ≤ s) (hn : (2*s+2)^2 ≤ n)
    (l : List (Trial n)) (hc : Cooling l) (hl : l.length ≤ t) :
    initial l ≤ ceiling s + remainder s n a b t := by
  obtain ⟨p,r,rfl,hc,hp,hr⟩ := separate b l hc
  rw [List.length_append] at hl
  have hp' : p.length ≤ t := by omega
  have hr' : r.length ≤ t := by omega
  have h₀ : initial p ≤ cost n t := by
    have hu := warm_bound p hc (fun c hd => unit_rate.1.trans (h.warm.trans (hp c hd)))
    exact hu.trans ((le_add_of_nonneg_right (by positivity)).trans (combine n hp' (Nat.zero_le t)))
  obtain ⟨hd,hq⟩ := hot_prefix h hn p hc hp
  have hx := suffix_bound h hs hn r hr (reach_nonneg p start_nonneg) (checkpoint_total p) hd
  have hh := split_bound p r
  have he := h.loss_nonneg n
  have hu := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hp')
    (show 0 ≤ 2*loss s n a b by positivity)
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr')
    (add_nonneg (pow_nonneg h.decay.2.1.le n) he)
  unfold remainder
  change value (checkpoint p) (extra [] r) ≤ active (checkpoint p) + _ at hx
  linarith only [h₀,hq,hx,hh,hu,hv]

/-- At any fixed band width the full residual tends to zero with
polynomially many proposals. -/
theorem remainder_limit {s : ℕ} {a b : ℝ} (h : Chosen s a b) (A k : ℕ) :
    Tendsto (fun n => remainder s n a b (A*n^k)) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one k h.decay.1.1.le h.decay.1.2
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one k h.decay.2.1.le h.decay.2.2
  have hm := (polynomial_cost A k).add
    ((h₂.add (h₁.const_mul (3*b⁻¹))).const_mul (A:ℝ))
  simp only [mul_zero,add_zero] at hm
  refine hm.congr' (Eventually.of_forall fun n => ?_)
  simp only [remainder,loss,Nat.cast_mul,Nat.cast_pow]
  ring

/-- The success probability cannot exceed one half by a fixed
positive amount along any polynomial proposal budget, uniformly over
all prescribed choices of sites and decreasing temperatures. -/
theorem half_upper (A k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : List (Trial n), Cooling l → l.length ≤ A*n^k →
      initial l < 1/2 + ε := by
  obtain ⟨s,hs,hc⟩ := ceiling_close (half_pos hε)
  obtain ⟨a,b,h⟩ := choose s
  have hm := (remainder_limit h A k).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hm,eventually_ge_atTop ((2*s+2)^2)] with n hn h₀
  intro l hl ht
  change remainder s n a b (A*n^k) < ε/2 at hn
  exact (untracked h hs h₀ l hl ht).trans_lt (by linarith)

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
