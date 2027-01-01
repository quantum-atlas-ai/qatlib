/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.LayerK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging the leading costs against actual layer probabilities
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking
variable {x : Fin (n+1) → ℝ}

/-- Actual scaled endpoint energy for arbitrary q. -/
def P (q : ℕ) (x : Fin (n+1) → ℝ) := scale n*mean x (symHP q n)

/-- Actual scaled energy at any point of the linear interpolation. -/
def E (q : ℕ) (x : Fin (n+1) → ℝ) (s : ℝ) := scale n*mean x (symH q n s)

/-- Expectation of a function of the scaled weight. -/
def avg (x : Fin (n+1) → ℝ) (f : ℝ → ℝ) :=
  ∑ i, (x i)^2*f (position n i.val)

/-- The scaled energy is affine with the original kinetic normalization. -/
theorem affine (q : ℕ) (x : Fin (n+1) → ℝ) (s : ℝ) :
    E q x s = (1-s)*kinetic x+s*P q x := by
  rw [E,symH,mean_add,mean_smul,mean_smul,kinetic,P]
  ring

/-- Exact physical measurement formula for the endpoint cost. -/
theorem P_eq (q : ℕ) (x : Fin (n+1) → ℝ) :
    P q x = ∑ i, (x i)^2*cost q n i.val := by
  rw [P,symHP,mean_diag,mul_sum]
  exact sum_congr rfl fun i _ => by rw [cost]; ring

/-- Monotonicity in q transfers the known q=3 cost lower bounds. -/
theorem P_three (hq : 3 ≤ q) (x : Fin (n+1) → ℝ) : problem x ≤ P q x := by
  rw [Tracking.problem_mean,P_eq]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (cost_three hq (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)

/-- The leading cubic comparison holds for arbitrary normalized amplitudes. -/
theorem P_range (q : ℕ) (hn : 0 < n) (hx : ∑ i, (x i)^2 = 1) :
    avg x (gSym q)-error q n ≤ P q x ∧ P q x ≤ avg x (gSym q) := by
  have h : (∑ i, (x i)^2*error q n) = error q n := by rw [← sum_mul,hx,one_mul]
  rw [P_eq,avg,← h,← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (cost_bounds q hn (Nat.le_of_lt_succ i.isLt)).1 (sq_nonneg _)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (cost_bounds q hn (Nat.le_of_lt_succ i.isLt)).2 (sq_nonneg _)

/-- The true kinetic energy is bounded below by the average kinetic profile. -/
theorem kinetic_avg (q : ℕ) (hn : 1000000 ≤ n) (hx : ∑ i, (x i)^2 = 1) :
    avg x K-error q n ≤ kinetic x := by
  have h : (∑ i, (x i)^2*error q n) = error q n := by rw [← sum_mul,hx,one_mul]
  apply le_trans _ (kinetic_bound (by omega) _)
  rw [avg,← h,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (kinetic_cost q hn (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)

/-- Lower comparison for the average full potential, uniform in s. -/
theorem avg_bound (q : ℕ) (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : ∑ i, (x i)^2 = 1) :
    avg x (V q s) ≤ E q x s+error q n := by
  have h : avg x (V q s) = (1-s)*avg x K+s*avg x (gSym q) := by
    rw [avg,avg,avg,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold V; ring
  rw [h,affine]
  linarith only [mul_le_mul_of_nonneg_left (kinetic_avg q hn hx) (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left (P_range q (by omega) hx).1 hs.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
