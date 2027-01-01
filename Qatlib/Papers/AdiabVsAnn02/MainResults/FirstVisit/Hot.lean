/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Checkpoint
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Root
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Root probability at the end of any high-temperature prefix

This proof propagates the actual state law. Leaf proposals keep the root
marginal unchanged, while root proposals have controlled errors from both
tails at every step. The number and location of root proposals are arbitrary.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

variable {s : ℕ} {a b e x : ℝ} {p : State n → ℝ}

/-- Propagate the root interval through one hotter proposal. -/
theorem one_hot (h : Chosen s a b) (hn : (2*s+2)^2 ≤ n) (he : 0 ≤ e)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1) (hd : ∀ z, p z ≤ density b n)
    (hq : Inside s (x^block s n) e (active p))
    (d : Trial n) (hr : d.bath.rate ≤ x) :
    Inside s (d.bath.rate^block s n) (e+2*loss s n a b) (active (push d p)) := by
  have hr₀ := d.bath.rate_bounds.1
  have hv := pow_nonneg hr₀ (block s n)
  have hi := hq.lower hv (pow_le_pow_left₀ hr₀ hr _) le_rfl
  rcases d with ⟨i,d⟩
  cases i with
  | none =>
    have hs := root_bounds hn h.1 hp ht hd d
    exact hi.move ⟨hv,pow_le_one₀ hr₀ d.rate_bounds.2⟩ he hs.1 hs.2
  | some i =>
    rw [active_leaf]
    exact hi.lower hv le_rfl (le_add_of_nonneg_right (mul_nonneg (by norm_num) (h.loss_nonneg _)))

private theorem propagate (h : Chosen s a b) (hn : (2*s+2)^2 ≤ n)
    (l : List (Trial n)) (hc : Cooling l) (hl : ∀ c ∈ l, b ≤ c.bath.rate)
    (hx : b ≤ x) (hu : ∀ c ∈ l, c.bath.rate ≤ x) (he : 0 ≤ e)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1) (hd : ∀ z, p z ≤ cover x z)
    (hq : Inside s (x^block s n) e (active p)) :
    (∀ z, reach p l z ≤ density b n) ∧
      active (reach p l) ≤ ceiling s + e + l.length * (2*loss s n a b) := by
  induction l generalizing x e p with
  | nil =>
    simp only [reach,List.foldl_nil,List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    exact ⟨fun z => (hd z).trans (cover_density h.pos h.lt.le hx z),hq.2⟩
  | cons c l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hc
    have hb := hl _ (List.mem_cons_self ..)
    have hr := hu _ (List.mem_cons_self ..)
    have hv := one_hot h hn he hp ht
      (fun z => (hd z).trans (cover_density h.pos h.lt.le hx z)) hq c hr
    have hm := ih h₂ (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hb h₁
      (add_nonneg he (mul_nonneg (by norm_num) (h.loss_nonneg _))) (push_nonneg c hp)
      ((push_total _ _).trans ht) (dominated hd c (h.pos.trans_le hb) hr) hv
    refine ⟨hm.1,hm.2.trans_eq ?_⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- A high-temperature prefix preserves a uniform density bound and
keeps the root-on probability below the selected endpoint plus its
accumulated tail allowance. -/
theorem hot_prefix (h : Chosen s a b) (hn : (2*s+2)^2 ≤ n)
    (l : List (Trial n)) (hc : Cooling l) (hl : ∀ c ∈ l, b ≤ c.bath.rate) :
    (∀ z, checkpoint l z ≤ density b n) ∧
      active (checkpoint l) ≤ ceiling s + l.length * (2*loss s n a b) := by
  have hq : Inside s ((1:ℝ)^block s n) 0 (active (start n)) := by
    rw [one_pow,active_start]
    exact inside_fair s
  have he := propagate h hn l hc hl h.lt.le (fun c _ => c.bath.rate_bounds.2) le_rfl
    start_nonneg (start_total n) (by rw [cover_one]; exact fun _ => le_rfl) hq
  simpa only [add_zero,checkpoint] using he

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
