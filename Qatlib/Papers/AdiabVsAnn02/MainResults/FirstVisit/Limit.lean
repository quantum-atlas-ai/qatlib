/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Polynomial schedules and the cost of keeping positive success

The complete trajectory includes the initial state, the threshold crossing,
and every subsequent proposal. The error is in total variation at the first
bath of temperature at most one, if the sequence reaches such a bath.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

open Filter
open scoped Topology

/-- First visits under a uniform initial law have nonnegative probability. -/
theorem initial_nonneg (l : List (Trial n)) : 0 ≤ initial l := by
  rw [initial_eq]
  exact sum_nonneg fun z _ => mul_nonneg (by positivity) (success_bounds _ _ _).1

/-- The common cost tends to zero with every polynomial proposal cap. -/
theorem polynomial_cost (a k : ℕ) :
    Tendsto (fun n => cost n (a*n^k)) atTop (𝓝 0) := by
  let r : ℝ := 9999/10000
  have hr : r < 1 := by norm_num [r]
  have h₀ : 0 ≤ r := by norm_num [r]
  have ha := tendsto_pow_const_mul_const_pow_of_lt_one (k+k) h₀ hr
  have hb := tendsto_pow_const_mul_const_pow_of_lt_one k h₀ hr
  have hc := tendsto_pow_atTop_nhds_zero_of_lt_one h₀ hr
  have hh := ((ha.const_mul ((a:ℝ)^2)).add ((hb.const_mul (2*a:ℝ)).add hc)).const_mul 7
  simp only [mul_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [cost,r,Nat.cast_mul,Nat.cast_pow,pow_add]
  ring

/-- Under a polynomial budget and a vanishing one-checkpoint error,
the probability of finding the optimum at any time tends to zero. -/
theorem polynomial (l : ∀ n, List (Trial n)) (δ : ℕ → ℝ) (a k : ℕ)
    (hc : ∀ᶠ n in atTop, Cooling (l n))
    (hl : ∀ᶠ n in atTop, (l n).length ≤ a*n^k)
    (hδ : ∀ᶠ n in atTop, 0 ≤ δ n) (ht : ∀ᶠ n in atTop, Near (l n) (δ n))
    (he : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => initial (l n)) atTop (𝓝 0) := by
  have h := (polynomial_cost a k).add he
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun n => initial_nonneg (l n)) ?_
  filter_upwards [hc,hl,hδ,ht] with n h₁ h₂ h₃ h₄
  exact full_bound _ h₁ h₃ h₄ h₂

/-- A concrete exponential lower bound for the number of proposals
at a fixed positive success margin above the tracking error. -/
theorem exponential {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : List (Trial n), ∀ δ : ℝ,
      Cooling l → 0 ≤ δ → Near l δ → δ + ε ≤ initial l →
      (100001/100000:ℝ)^n < l.length + 1 := by
  let b : ℝ := 100001/100000
  have hb : b > 0 := by norm_num [b]
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [b] : (0:ℝ) ≤ b^2 * (9999/10000)) (by norm_num [b])).const_mul 7
  rw [mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with n hn
  intro l δ hc hδ ht hp
  by_contra! h
  have hh := full_bound l hc hδ ht le_rfl
  have hu : cost n l.length ≤ 7*(b^2*(9999/10000:ℝ))^n := by
    rw [cost,mul_pow,← pow_mul,mul_comm 2 n,pow_mul,← mul_assoc]
    gcongr
  change 7*(b^2*(9999/10000:ℝ))^n < ε at hn
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
