/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Bridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# All visits during a cooling schedule down to temperature one

The very hot part only requires domination by a scaled Gibbs weight. At
the first rate below 63/64 the intermediate bound applies to the entire
remaining schedule. No equilibrium-tracking assumption is made here.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Starting from a law already dominated by the hot-bath envelope,
the cumulative excess is small throughout a warm cooling prefix. -/
theorem warm_excess (l : List (Trial n)) (hc : Cooling l)
    (hl : ∀ c ∈ l, 1/3 ≤ c.bath.rate)
    {x : ℝ} {p : State n → ℝ} (hx : 63/64 ≤ x) (hr : ∀ c ∈ l, c.bath.rate ≤ x)
    (hn : ∀ z, 0 ≤ p z) (hp : ∀ z, p z ≤ cover x z) :
    value p (excess l) ≤ budget n l.length := by
  induction l generalizing x p with
  | nil => exact bridge [] hc hl (by simp) hx hp
  | cons c l ih =>
    have he := (List.pairwise_cons.mp hc).1
    have hh := (List.pairwise_cons.mp hc).2
    have hu := hr _ (List.mem_cons_self ..)
    rcases le_total c.bath.rate (63/64) with hb|hb
    · refine bridge _ hc hl ?_ hx hp
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact hb
      · exact (he d hd).trans hb
    have ht := ih hh (fun d hd => hl d (List.mem_cons_of_mem _ hd)) hb he
      (push_nonneg c hn) (dominated hp c (by linarith) hu)
    refine (value_mono hn (excess_step c l)).trans ?_
    rw [value_add,adjoint,List.length_cons]
    exact (add_le_add (current hx hp) ht).trans (budget_step _ _)

/-- Cost of visits up to the first crossing of temperature one. -/
def warmCost (n t : ℕ) := budget n t + t * allowance n

/-- Probability of an earlier visit starting uniformly, even if the
law during the warm segment is far from equilibrium. -/
theorem warm_bound (l : List (Trial n)) (hc : Cooling l)
    (hl : ∀ c ∈ l, 1/3 ≤ c.bath.rate) : initial l ≤ warmCost n l.length := by
  have he := warm_excess l hc hl (by norm_num : (63/64:ℝ) ≤ 1)
    (fun c _ => c.bath.rate_bounds.2) start_nonneg (by rw [cover_one]; exact fun _ => le_rfl)
  have ht := value_mono (p := start n) start_nonneg (restore l)
  rw [value_add] at ht
  have hm : value (start n) (fun _ => l.length * allowance n) = l.length * allowance n := by
    rw [value,← sum_mul,start_total,one_mul]
  rw [hm] at ht
  rw [initial_eq]
  exact ht.trans (add_le_add he le_rfl)

/-- The unit-temperature rate belongs to the intermediate range. -/
theorem unit_rate : Real.exp (-1) ∈ Set.Icc (1/3:ℝ) (1/2) := by
  rw [Real.exp_neg,inv_eq_one_div]
  exact ⟨(one_div_le_one_div (by norm_num) (Real.exp_pos _)).mpr Real.exp_one_lt_three.le,
    (one_div_le_one_div (Real.exp_pos _) (by norm_num)).mpr Real.exp_one_gt_two.le⟩

/-- The original uniform input and any prescribed sequence at
temperatures at least one satisfy the finite visit bound. -/
theorem until_one (l : List (Trial n)) (hc : Cooling l)
    (hl : ∀ c ∈ l, Real.exp (-1) ≤ c.bath.rate) :
    initial l ≤ (64/63:ℝ) * (l.length+1:ℝ)^2 * (17/18:ℝ)^n +
      l.length * (2*(9999/10000:ℝ)^n) :=
  warm_bound l hc (fun c hd => unit_rate.1.trans (hl c hd))

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
