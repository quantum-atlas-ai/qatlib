/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.One
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The true optimal average query cost, including concentrated laws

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

open scoped ENNReal

private theorem unit_average {p T : Fin n → ℝ} (hp : IsProbDist n p)
    (h : ∀ x, 0<p x → 1 ≤ T x) : 1 ≤ average p T := by
  rw [← hp.2]
  refine sum_le_sum (fun x _ => ?_)
  rcases (hp.1 x).eq_or_lt with he|he
  · simp [← he]
  · exact le_mul_of_one_le_right he.le (h x he)

/-- The first query costs at least one even for a point-mass prior,
since validity applies to all possible singletons. -/
theorem feasible_one (hn : 2 ≤ n) {p : Fin n → ℝ} (hp : IsProbDist n p)
    {v : ℝ} (h : Achieves p v) : 1 ≤ v := by
  cases h with
  | finite h a =>
    exact unit_average hp fun x _ => finite_one hn (access_rule h).1 a x
  | looping h a hf =>
    rw [finite_risk hp hf]
    exact unit_average hp fun x hx =>
      machine_one hn (access_rule h).1 a x ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal (supported hf hx)).symm.le

/-- The optimum satisfies both constants of the source comparison
and the stronger affine lower bound, allowing every finite workspace. -/
theorem bounds (hn : 0<n) {p : Fin n → ℝ} (hp : IsProbDist n p)
    (ho : Antitone p) :
    (adviceSqrtSum p - 1)/2 ≤ optimum p ∧
    optimum p ≤ Real.pi * Real.exp 1 * adviceSqrtSum p := by
  have h : average p Geometric.latency ∈ {v | Achieves p v} := attained n hn p
  have hl : ∀ r ∈ {v | Achieves p v}, (adviceSqrtSum p - 1)/2 ≤ r :=
    fun _ hv => feasible_lower hp ho hv
  refine ⟨le_csInf ⟨_,h⟩ hl,(csInf_le ⟨_,hl⟩ h).trans ?_⟩
  apply le_trans _ (prop_2_1 n hn p hp.1 hp.2)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Geometric.latency_le i) (hp.1 i)

/-- Nonsingular multiplicative comparison for every nontrivial list,
including priors concentrated almost entirely on rank one. -/
theorem multiplicative (hn : 2 ≤ n) {p : Fin n → ℝ} (hp : IsProbDist n p)
    (ho : Antitone p) :
    1 ≤ optimum p ∧ adviceSqrtSum p ≤ 3 * optimum p ∧
    optimum p ≤ Real.pi * Real.exp 1 * adviceSqrtSum p := by
  have hn' : 0<n := by omega
  have hu : 1 ≤ optimum p :=
    le_csInf ⟨_,attained n hn' p⟩ fun _ hv => feasible_one hn hp hv
  obtain ⟨hl,hh⟩ := bounds hn' hp ho
  exact ⟨hu,by linarith only [hu,hl],hh⟩

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
