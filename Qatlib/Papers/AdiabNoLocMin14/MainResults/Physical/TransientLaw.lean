/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.LimitLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Detailed balance and convergence with a transient directed three-cycle

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical


open Chain

namespace Transient

/-- Advance the directed cycle while fixing the absorbing state. -/
def turn : Fin 4 → Fin 4 := ![0,2,3,1]

/-- Point mass used as the common limiting law. -/
def point (j : Fin 4) : ℝ := if 0 = j then 1 else 0

/-- With equal probability reset to zero or advance one step around the cycle. -/
def transition : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
  point j/2 + (if turn i = j then 1 else 0)/2

/-- Transition probabilities sum to one even at the absorbing state. -/
theorem stochastic : Stochastic transition := by
  constructor
  · intro i j
    simp only [transition,of_apply,point]
    split <;> split <;> norm_num
  · intro i
    simp only [transition,of_apply,point,Finset.sum_add_distrib,← Finset.sum_div]
    norm_num

/-- Detailed balance holds solely because all transient masses vanish. -/
theorem reversible : Reversible transition point := by
  intro i j
  by_cases hi : i = 0
  · subst i
    fin_cases j <;> norm_num [transition,point,turn]
  by_cases hj : j = 0
  · subst j
    simp [transition,point,turn,Ne.symm hi]
  simp [point,Ne.symm hi,Ne.symm hj]

/-- The matrix powers satisfy an elementary two-row recurrence. -/
theorem recurrence (n : ℕ) (i j : Fin 4) :
    (transition^(n+1)) i j =
      (transition^n) 0 j/2 + (transition^n) (turn i) j/2 := by
  rw [pow_succ',Matrix.mul_apply]
  simp only [transition,of_apply,point,add_mul,Finset.sum_add_distrib,
    div_mul_eq_mul_div,← Finset.sum_div,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte]

/-- The zero row is already stationary. -/
theorem absorbed (n : ℕ) (j : Fin 4) : (transition^n) 0 j = point j := by
  induction n with
  | zero => simp [Matrix.one_apply,point]
  | succ n ih =>
    rw [recurrence,show turn 0 = 0 from rfl,ih]
    ring

/-- Surviving transient mass is at most the corresponding geometric tail. -/
theorem tail (n : ℕ) (i j : Fin 4) :
    |(transition^n) i j-point j| ≤ (1/2:ℝ)^n := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply,point]
    split <;> split <;> norm_num
  | succ n ih =>
    rw [recurrence,absorbed,show point j/2+(transition^n) (turn i) j/2-point j =
      ((transition^n) (turn i) j-point j)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      pow_succ]
    linarith [ih (turn i)]

/-- This chain satisfies the common-limit condition printed in (15). -/
theorem converges : Common transition point := by
  intro i j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun n => abs_nonneg _) (fun n => tail n i j)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- No cut has two positive sides in this example. -/
theorem no_cut (S : Finset (Fin 4)) :
    min (∑ i ∈ S, point i) (∑ i ∈ Sᶜ, point i) = 0 := by
  by_cases h : 0 ∈ S <;> simp [point,h]

end Transient

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
