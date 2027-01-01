/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.On
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Joining the high-temperature and intermediate bounds

The density overhead incurred at the top of the cooling schedule is
compatible with the cap charge. It does not multiply the common reserve
for root proposals outside that cap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Any payoff beyond its reserve may be estimated by the uniform
mean times the high-temperature density bound. -/
theorem value_bound {x : ℝ} {p f : State n → ℝ} (hx : 63/64 ≤ x)
    (hp : ∀ z, p z ≤ cover x z) (hf : ∀ z, 0 ≤ f z) :
    value p f ≤ (64/63:ℝ)^(n+1) * value (start n) f := by
  rw [value,value,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hp z).trans (cover_bound hx z)) (hf z)

/-- Mean excess starting with the fair root and leaves for a whole
schedule in the intermediate range. -/
theorem intermediate (l : List (Trial n)) (hc : Cooling l)
    (hl : ∀ c ∈ l, 1/3 ≤ c.bath.rate)
    (hu : ∀ c ∈ l, c.bath.rate ≤ 63/64) :
    value (start n) (excess l) ≤ (l.length+1:ℝ)^2 * (119/128:ℝ)^n := by
  have ha : avg (fair n) (fun z => excess l (false,z)) ≤ l.length * (119/128:ℝ)^n := by
    simp only [avg,fair_mass,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (off_sum l hu) (by positivity :
      0 ≤ (1/2:ℝ)^n)).trans ?_
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (Nat.cast_nonneg _)
  have hb := on_bound l hc hl hu (by norm_num : (1/3:ℝ) ≤ 1)
    (fun c _ => c.bath.rate_bounds.2) (fair_range n)
  simp only [on,ones_fair] at hb
  have h : (l.length:ℝ) ≤ (l.length+1:ℝ)^2 := by nlinarith
  rw [start_value]
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (119/128:ℝ)^n)]

/-- Upper bound on cumulative excess for t proposals, including both
ends of the run. -/
def budget (n t : ℕ) := (64/63:ℝ) * (t+1:ℝ)^2 * (17/18:ℝ)^n

/-- The budget pays at least one initial contribution at each step. -/
theorem budget_step (n t : ℕ) : budget n 0 + budget n t ≤ budget n (t+1) := by
  simp only [budget,Nat.cast_zero,Nat.cast_add,Nat.cast_one,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) t]

/-- The intermediate bound absorbs the cost of an initial law which
was reached by any allowed high-temperature prefix. -/
theorem bridge (l : List (Trial n)) (hc : Cooling l)
    (hl : ∀ c ∈ l, 1/3 ≤ c.bath.rate)
    (hu : ∀ c ∈ l, c.bath.rate ≤ 63/64)
    {x : ℝ} {p : State n → ℝ} (hx : 63/64 ≤ x) (hp : ∀ z, p z ≤ cover x z) :
    value p (excess l) ≤ budget n l.length := by
  refine (value_bound hx hp (excess_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (intermediate l hc hl hu) (by positivity :
    0 ≤ (64/63:ℝ)^(n+1))).trans_eq ?_
  rw [budget,pow_succ (64/63:ℝ)]
  calc
    _ = (64/63:ℝ) * (l.length+1:ℝ)^2 * ((64/63:ℝ)^n * (119/128:ℝ)^n) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

/-- A single target visit under this envelope costs at most the
zero-step budget. -/
theorem current {x : ℝ} {p : State n → ℝ} (hx : 63/64 ≤ x) (hp : ∀ z, p z ≤ cover x z) :
    value p reward ≤ budget n 0 := by
  simpa only [List.length_nil,show (excess (n := n) []) = reward from funext excess_nil]
    using bridge [] (by simp [Cooling]) (by simp) (by simp) hx hp

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
