/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Growth
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Optimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constant-factor guarantee for every fixed geometric schedule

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

namespace Geometric.Family
variable (b : Ratio)

/-- A finite coefficient depending only on the fixed growth ratio. -/
def factor (b : Ratio) : ℝ := 3 * b.val / (Real.sqrt b.val - 1)

theorem factor_positive : 0 < factor b :=
  div_pos (mul_pos (by norm_num) (base_pos b)) (sub_pos.mpr (root_gt b))

theorem pointwise (x : Fin n) :
    latency b x ≤ factor b * Real.sqrt ((x.val:ℝ)+1) := by
  have ht := reached_width b x
  have hv := sub_pos.mpr (root_gt b)
  calc
    _ ≤ ∑ j ∈ range (stage b x+1), 3 * Real.sqrt b.val ^ j :=
      sum_le_sum fun j _ => block_price b n j
    _ = 3 * ((Real.sqrt b.val^(stage b x+1)-1)/(Real.sqrt b.val-1)) := by
      rw [← mul_sum,geom_sum_eq (root_gt b).ne']
    _ ≤ 3 * ((b.val*Real.sqrt ((x.val:ℝ)+1))/(Real.sqrt b.val-1)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans ht) hv.le)
        (by norm_num)
    _ = _ := by unfold factor;ring

/-- The strategy needs only the ranking. It uses neither the prior weights
nor a promise that each weight is positive. -/
def exact_search (e : Layout n d) (z : Fin d) : Exact (query e) where
  strategy := plan b e z
  initial := column z (Ket z)
  normalized := by rw [column_mass,measureProb_univ (normalized_ket z)]
  valid := by
    intro x
    simpa [play,reward] using search b e z x 1 0

theorem fee (e : Layout n d) (z : Fin d) (x : Fin n) :
    time (exact_search b e z) x = latency b x := by
  simpa [play,reward,time,exact_search] using search b e z x 0 1

theorem attainable (hn : 0 < n) (p : Fin n → ℝ) : Achieves p (average p (latency b)) := by
  let z := (⟨0,by omega⟩ : Fin (n*2))
  have h := Achieves.finite (.phase (basic n)) (exact_search b (basic n) z) (p := p)
  rw [funext (fee b (basic n) z)] at h
  exact h

/-- Every fixed growth ratio above one gives the optimal order. -/
theorem competitive (hn : 2 ≤ n) {p : Fin n → ℝ} (hp : IsProbDist n p) (ho : Antitone p) :
    optimum p ≤ average p (latency b) ∧
    average p (latency b) ≤ (3 * factor b) * optimum p := by
  have h : BddBelow {r | Achieves p r} :=
    ⟨_,fun _ hr => feasible_lower hp ho hr⟩
  refine ⟨csInf_le h (attainable b (by omega) p),?_⟩
  calc
    _ ≤ factor b * adviceSqrtSum p := by
      rw [average,adviceSqrtSum,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pointwise b x) (hp.1 x)
    _ ≤ factor b * (3 * optimum p) :=
      mul_le_mul_of_nonneg_left (multiplicative hn hp ho).2.1 (factor_positive b).le
    _ = _ := by ring

end Geometric.Family
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
