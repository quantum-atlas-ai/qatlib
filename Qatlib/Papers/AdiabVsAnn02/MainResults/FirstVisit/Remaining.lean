/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Hot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Cold continuations from the actual law without assuming tracking

On the off branch, rejected root proposals can be counted by charging the
acceptance probability and continuing with the original state. A leaf
proposal simply permutes that branch, preserving the density bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

variable {s : ℕ} {a b : ℝ}

private theorem root_cost (h : Chosen s a b) (hs : 1 ≤ s) (hn : (2*s+2)^2 ≤ n)
    (l : List (Trial n)) {d : Bath} (hd : d.rate ≤ b) (z : Bits n) :
    success (⟨none,d⟩::l) false z ≤ slow b ^ n + tails s a z + success l false z := by
  let x := d.accept (energy (true,z)-energy (false,z))
  have h₀ : 0 ≤ x := (d.bounds _).1
  have h₁ : x ≤ slow b ^ n + tails s a z :=
    (activate hn h.1 d z).2.trans (add_le_add (h.suppression hs hn d.rate_bounds.1 hd) le_rfl)
  rw [success,hit,ite_eq_right (show ¬goal (false,z) by simp [goal])]
  change x * success l true z + (1-x) * success l false z ≤ _
  exact add_le_add ((mul_le_of_le_one_right h₀ (success_bounds _ _ _).2).trans h₁)
    (mul_le_of_le_one_left (success_bounds _ _ _).1 (sub_le_self _ h₀))

private theorem flip_cost (p : Bits n → ℝ) (l : List (Trial n)) (i : Fin n) (d : Bath) :
    (∑ z, p z * success (⟨some i,d⟩::l) false z) =
      ∑ z, p (flip i z) * success l false z := by
  apply Fintype.sum_equiv (flipPerm i)
  intro z
  change _ = p (flip i (flip i z)) * success l false (flip i z)
  rw [flip_twice,leaf_off]

/-- Starting with the off part of an arbitrary dominated law,
the chance of visiting the optimum stays small on the entire cold suffix. -/
theorem suffix_off (h : Chosen s a b) (hs : 1 ≤ s) (hn : (2*s+2)^2 ≤ n)
    (l : List (Trial n)) (hl : ∀ c ∈ l, c.bath.rate ≤ b)
    {p : Bits n → ℝ} (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z ≤ 1)
    (hd : ∀ z, p z ≤ density b n) :
    (∑ z, p z * success l false z) ≤ l.length * (slow b ^ n + loss s n a b) := by
  have h₀ := pow_nonneg h.decay.2.1.le n
  have he := add_nonneg h₀ (h.loss_nonneg n)
  induction l generalizing p with
  | nil => simp [success,hit,goal]
  | cons c l ih =>
    have hc := hl _ (List.mem_cons_self ..)
    have hg (d) (hr : d ∈ l) := hl d (List.mem_cons_of_mem _ hr)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    rcases c with ⟨i,d⟩
    cases i with
    | none =>
      refine (sum_le_sum (s := univ) fun z _ =>
        mul_le_mul_of_nonneg_left (root_cost h hs hn l hc z) (hp z)).trans ?_
      conv_lhs => simp only [mul_add,sum_add_distrib,← sum_mul]
      exact add_le_add (add_le_add (mul_le_of_le_one_left h₀ ht) (tail_cost h.1 hd))
        (ih hg hp ht hd)
    | some i =>
      rw [flip_cost]
      have hm : (∑ z, p (flip i z)) = ∑ z, p z := Equiv.sum_comp (flipPerm i) p
      exact le_add_of_nonneg_of_le he (ih hg (fun _ => hp _) (hm.le.trans ht) (fun _ => hd _))

/-- Without tracking, count the entire on branch as a possible visit,
and use the density bound for everything else. -/
theorem suffix_bound (h : Chosen s a b) (hs : 1 ≤ s) (hn : (2*s+2)^2 ≤ n)
    (r : List (Trial n)) (hr : ∀ c ∈ r, c.bath.rate ≤ b)
    {p : State n → ℝ} (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hd : ∀ z, p z ≤ density b n) :
    value p (extra [] r) ≤ active p + r.length * (slow b ^ n + loss s n a b) := by
  have ha : 0 ≤ active p := sum_nonneg fun z _ => hp (true,z)
  have hh := (inactive_mass ht).le.trans (sub_le_self _ ha)
  rw [value,Fintype.sum_prod_type,Fintype.sum_bool]
  apply add_le_add
  · exact sum_le_sum fun z _ =>
      mul_le_of_le_one_right (hp _) (extra_bounds _ _).2
  · have he (z : Bits n) : extra [] r (false,z) = success r false z := by
      simp [extra,hit,goal,success]
    simp only [he]
    exact suffix_off h hs hn r hr (fun z => hp (false,z)) hh (fun z => hd (false,z))

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
