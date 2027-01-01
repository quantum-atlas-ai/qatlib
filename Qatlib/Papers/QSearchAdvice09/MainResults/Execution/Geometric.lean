/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Query complexity of the complete geometric search plan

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

namespace Geometric

/-- Compare the actual number of queries through the successful
round with the paper's analytic majorant. -/
theorem latency_le (x : Fin n) :
    latency x ≤ geometricSearchQueryUpper ((x.val:ℝ)+1) := by
  have hs := roots (stage x+1)
  have he := stop x
  have hb : (∑ i ∈ Finset.range (stage x+1), Real.exp ((i:ℝ)/2)) ≤
      2*(Real.exp 1 * Real.sqrt ((x.val:ℝ)+1)) := by linarith
  calc
    _ ≤ ∑ i ∈ Finset.range (stage x+1), (2+(Real.pi/4)*Real.exp ((i:ℝ)/2)) :=
      sum_le_sum (fun j _ => price_bound n j)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,
        geometricSearchQueryUpper]
      push_cast
      linarith only [log_stage x,mul_le_mul_of_nonneg_left hb
        (show 0 ≤ Real.pi/4 by positivity)]

/-- The assumed schedule majorant now follows from the executed blocks. -/
theorem pointwise (x : Fin n) :
    latency x ≤ Real.pi * Real.exp 1 * Real.sqrt ((x.val:ℝ)+1) :=
  (latency_le x).trans (geometricSearchQueryUpper_le _ (by positivity))

/-- Proposition 2.1 with the physical search plan, its decoder and
the actual average number of calls. The weights may include zeros. -/
theorem upper (e : Layout n d) (z : Fin d) {p : Fin n → ℝ} (hp : IsProbDist n p) :
    (∀ x, play (query e x) (plan e z) z (Ket z) x 1 0 = 1) ∧
    average p (fun x => play (query e x) (plan e z) z (Ket z) x 0 1) ≤
      Real.pi * Real.exp 1 * adviceSqrtSum p := by
  constructor
  · intro x
    simp [search]
  · simp only [search,zero_add,one_mul,average,adviceSqrtSum]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pointwise i) (hp.1 i)

end Geometric
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
