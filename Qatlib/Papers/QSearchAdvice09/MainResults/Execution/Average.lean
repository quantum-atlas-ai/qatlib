/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Expense
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Prior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corollary 3.3 including null labels and total oracle calls

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

namespace Unknown
variable {p : Fin n → ℝ}

/-- On impossible targets only the uniform complexity statement is made.
Their contribution to the distribution average is exactly zero. -/
theorem corollary (hn : 0 < n) (hp : IsProbDist n p) :
    total p ≤
      249 * (∑ x ∈ univ.filter (fun i => 1 / (n:ℝ) < p i), Real.sqrt (p x)) +
      159 * Real.sqrt n * (∑ x ∈ univ.filter (fun i => p i ≤ 1 / (n:ℝ)), p x) + 4 := by
  let f := fun x => if 0 < p x then expense n (p x) (algorithm n) / 3 else 0
  have hf (x : Fin n) : f x ≤ min (83 / Real.sqrt (p x) + 4/3) (53 * Real.sqrt n) := by
    dsimp only [f]
    split
    · next h => linarith only [(individual hp x).2.2 h]
    · exact le_min (by positivity) (by positivity)
  have hs : total p / 3 ≤ ∑ x, p x * f x := by
    rw [total,sum_div]
    refine sum_le_sum fun x _ => ?_
    rcases (hp.1 x).eq_or_lt with he|he
    · simp [← he]
    · simp only [f,ite_eq_left he,mul_div_assoc,le_refl]
  have hh := cor_3_3 n hn p f (total p / 3) hp.1 hp.2 hf hs
  linarith only [hh]

end Unknown
end Strategy

namespace Prior
open Strategy.Unknown Filter Asymptotics
variable {k : ℝ} {n : ℕ}

/-- Algorithm 3 total, including both advice directions. -/
def T (k : ℝ) (n : ℕ) := Strategy.Unknown.total (powerLawProb k n)

theorem proxy (k : ℝ) (hn : 1 ≤ n) :
    T k n ≤ 3 * powerLawTstarBound k n := by
  have hh := corollary hn (law hn k)
  rw [sum_filter,sum_filter] at hh
  unfold T powerLawTstarBound
  linarith only [hh]

theorem controlled (k : ℝ) : IsBigO atTop (T k) (powerLawTstarBound k) := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : 0 ≤ T k n := total_nonneg (law hn k)
  rw [Real.norm_of_nonneg h,Real.norm_of_nonneg (powerLawTstarBound_nonneg k n hn)]
  exact proxy k hn

/-- The worst-case cutoff gives this bound directly, even at k = −1. -/
theorem uniform_growth (k : ℝ) : IsBigO atTop (T k) (fun n => Real.sqrt (n:ℝ)) := by
  refine IsBigO.of_bound 159 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : 0 ≤ T k n := total_nonneg (law hn k)
  rw [Real.norm_of_nonneg h,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact uniform (law hn k)

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
