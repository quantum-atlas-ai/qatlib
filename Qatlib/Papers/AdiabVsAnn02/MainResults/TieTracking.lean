/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieGibbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tracking the normalized Gibbs law throughout the run

The comparison is uniform over time and all payoffs in the unit
interval. In particular it bounds the total variation distance,
as witnessed by arbitrary event indicators.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Filter
open scoped Topology Classical
variable {n t : ℕ} {f : Bits n → ℝ}

/-- The time-t evolution uses a prefix of one predetermined schedule. -/
theorem prefix_eq (ht : t ≤ n^5) :
    (schedule n (n^5)).take t = schedule n t := by
  simp only [schedule,← List.map_take,List.take_range,min_eq_left ht]

/-- One error bound, independent of the time and of the test. -/
def tolerance (n : ℕ) := 2002/(n:ℝ)+(n:ℝ)^5*(255/256:ℝ)^n

/-- The uniform tolerance tends to zero. -/
theorem tolerance_limit : Tendsto tolerance atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2002:ℝ)).add
    (tendsto_pow_const_mul_const_pow_of_lt_one 5 (r := (255/256:ℝ))
      (by norm_num) (by norm_num))
  rw [add_zero] at h
  exact h

/-- Tracking holds at each step for every bounded test of the string.
The target uses the true energy, including the perturbation. -/
theorem tracking (hn : 4 ≤ n) (ht : t ≤ n^5) (hf : Payoff f) :
    |actual n t f-gibbs n (bath n t) f| ≤ tolerance n := by
  apply (abs_sub_le _ (reference n (bath n t) f) _).trans
  apply (add_le_add (reference_bound hn ht hf) (gibbs_bound (by omega) _ hf)).trans_eq
  unfold tolerance
  ring

/-- Uniform tracking in the sense of Section 3. Every fixed
tolerance is met at all times of the same run for all events at
once, including both the hot start and the frozen endpoint. -/
theorem all_steps {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ n^5, ∀ f : Bits n → ℝ, Payoff f →
      |actual n t f-gibbs n (bath n t) f| < ε := by
  filter_upwards [eventually_ge_atTop 4,tolerance_limit.eventually (gt_mem_nhds hε)]
    with n hn he
  exact fun _ ht _ hf => (tracking hn ht hf).trans_lt he

/-- The comparison also gives a lower bound for the true terminal
probability of the all-one string without a Gibbs normalization loss. -/
theorem terminal_bound (hn : 4 ≤ n) (hf : Payoff f) :
    |actual n (n^5) f-f (fun _ => true)| ≤ 2/(n:ℝ)+(n:ℝ)^5*(255/256:ℝ)^n := by
  have he : reference n .frozen f = f (fun _ => true) := by
    have h (z : Bits n) :
        law (ones (fun _ => target Bath.frozen.rate)) z =
        if z=(fun _ => true) then (1:ℝ) else 0 := by
      split
      · rename_i hz
        simp [hz,law,ones,target,Bath.rate,bern]
      · rename_i hz
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [ones,target,Bath.rate,bern,hi]
    simp [reference,avg,h]
  have hh := reference_bound hn (le_refl (n^5)) hf
  rw [last (by omega),he] at hh
  exact hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
