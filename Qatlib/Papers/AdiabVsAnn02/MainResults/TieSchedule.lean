/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieReference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit polynomial cooling schedule

The transition model in Eq. (10) depends on the rate for a unit
increase. Lowering this rate linearly gives positive-temperature
steps followed by a single frozen step.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Barrier Real
variable {n t : ℕ}

/-- The intended unit-energy acceptance rate after t proposals. -/
def rate (n t : ℕ) := 1-(t:ℝ)/n^5

/-- Realize the schedule by finite inverse temperatures until
the last step, which uses the limiting rule at zero temperature. -/
def bath (n t : ℕ) : Bath :=
  if h : 0 < rate n t then .finite (-log (rate n t))
    (neg_nonneg.mpr (log_nonpos h.le (sub_le_self _ (by positivity))))
  else .frozen

/-- The entire prefix consists of precisely t uniform-site proposals. -/
def schedule (n t : ℕ) := (List.range t).map (fun j => bath n (j+1))

/-- Each proposal is charged, including proposals rejected by the bath. -/
theorem length (n t : ℕ) : (schedule n t).length = t := by simp [schedule]

/-- Consecutive prefixes are parts of a common schedule. -/
theorem schedule_next (n t : ℕ) :
    schedule n (t+1) = schedule n t ++ [bath n (t+1)] := by
  simp [schedule,List.range_succ]

/-- All prescribed rates are physical. -/
theorem rate_eq (hn : 0 < n) (ht : t ≤ n^5) : (bath n t).rate = rate n t := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : 0 ≤ rate n t := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast ht))
  unfold bath
  split
  · rename_i h
    rw [Bath.rate,neg_neg,exp_log h]
  · rename_i h
    exact le_antisymm he (le_of_not_gt h)

/-- The initial reference bath is infinitely hot. -/
theorem initial (hn : 0 < n) : (bath n 0).rate = 1 := by
  rw [rate_eq hn (by omega)]
  simp [rate]

/-- Every proper time has positive rate and hence finite inverse temperature. -/
theorem finite (hn : 0 < n) (ht : t < n^5) : 0 < (bath n t).rate := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [rate_eq hn ht.le,rate]
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast ht))

/-- The terminal transition uses the frozen rule. -/
theorem last (hn : 0 < n) : bath n (n^5) = .frozen := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp [bath,rate,ne_of_gt hp]

/-- The one-step change of rate is constant throughout the run. -/
theorem difference (hn : 0 < n) (ht : t+1 ≤ n^5) :
    (bath n t).rate - (bath n (t+1)).rate = 1/(n:ℝ)^5 := by
  rw [rate_eq hn (by omega),rate_eq hn ht,rate,rate,Nat.cast_add,Nat.cast_one]
  ring

/-- All prefixes are legitimate cooling schedules. -/
theorem cooling (hn : 0 < n) (ht : t ≤ n^5) : Cooled (schedule n t) := by
  unfold Cooled schedule
  rw [List.pairwise_map]
  have h := List.pairwise_lt_range (n := t)
  refine h.imp_of_mem ?_
  intro i j hi hj hij
  simp only [List.mem_range] at hi hj
  rw [rate_eq hn (by omega),rate_eq hn (by omega)]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (by exact_mod_cast show i+1 ≤ j+1 by omega) (by positivity)) _

/-- The zero probability in the one-coordinate equilibrium. -/
def target (r : ℝ) := r/(1+r)

/-- The comparison equilibrium has the required marginal bounds. -/
theorem target_balanced (b : Bath) :
    Balanced b.rate (fun _ : Fin n => target b.rate) := by
  have h := b.rate_bounds
  have hp : 0 < 1+b.rate := by linarith [h.1]
  intro i
  unfold target
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> nlinarith [h.1,h.2]

/-- The variation in target probability is bounded by that in rate. -/
theorem target_change {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    |target a-target b| ≤ a-b := by
  have hp : 0 < 1+b := by linarith
  have hq : 0 < 1+a := by linarith
  have he : target a-target b = (a-b)/((1+a)*(1+b)) := by
    unfold target; field_simp; ring
  rw [he,abs_of_nonneg (div_nonneg (sub_nonneg.mpr ha) (by positivity))]
  exact div_le_self (sub_nonneg.mpr ha) (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
