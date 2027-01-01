/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Ranking
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Algorithm 1 using only a ranking, in the original label order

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

namespace Ranking
open Geometric
variable (σ : Equiv.Perm (Fin n)) (e : Layout n d) (z : Fin d)

/-- Only an order of the addresses, not their probabilities, is used
to implement Algorithm 1. -/
def from_order : Exact (query e ∘ σ.symm) :=
  finite σ.symm (Family.exact_search euler e z)

theorem order_queries (x : Fin n) :
    time (from_order σ e z) x = latency (σ.symm x) :=
  Family.fee euler e z (σ.symm x)

/-- The mean of the executed procedure, measured at the physical
addresses, is exactly the rank-weighted mean of block prices. -/
theorem order_cost (p : Fin n → ℝ) :
    average p (time (from_order σ e z)) = average (p ∘ σ) latency := by
  have hh := average_eq σ.symm (Family.exact_search euler e z) (p ∘ σ)
  have he : (p ∘ σ) ∘ σ.symm = p := by ext i;simp
  rw [he,funext (Family.fee euler e z)] at hh
  exact hh

/-- Section 2.1: knowing the order suffices, for any physical input order
and any choice of tie breaking, even where some probabilities vanish. -/
theorem optimal_by_rank {p : Fin n → ℝ} (hn : 2 ≤ n) (hp : IsProbDist n p)
    (ho : Antitone (p ∘ σ)) :
    Access (query e ∘ σ.symm) ∧
    optimum p ≤ average p (time (from_order σ e z)) ∧
    average p (time (from_order σ e z)) ≤ Real.pi * Real.exp 1 * adviceSqrtSum (p ∘ σ) ∧
    average p (time (from_order σ e z)) ≤ (3 * Real.pi * Real.exp 1) * optimum p := by
  have hp' := law σ hp
  have hb := (Family.competitive euler hn hp' ho).1
  have hc := (multiplicative hn hp' ho).2.1
  rw [invariant] at hb hc
  have hd : average (p ∘ σ) latency ≤ Real.pi * Real.exp 1 * adviceSqrtSum (p ∘ σ) := by
    rw [average,adviceSqrtSum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pointwise i) (hp'.1 i)
  rw [order_cost]
  refine ⟨access σ.symm (.phase e),hb,hd,hd.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ Real.pi * Real.exp 1)
  linarith only [ht]

end Ranking
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
