/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-based block endpoints and the sign in Equation (2)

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

/-- One-based inclusive endpoints from the pseudocode of Algorithm 1. -/
theorem bounds (x : Fin n) (j : ℕ) : x ∈ block n j ↔
    offset j + 1 ≤ x.val+1 ∧ x.val+1 ≤ min (width j + offset j) n := by
  rw [block,Family.block,mem_filter,Family.advance]
  simp only [mem_univ,true_and,offset,width]
  omega

/-- At every positive round whose full block still fits, the printed
subtraction in Equation (2) loses at least the true right endpoint. -/
theorem printed_subtraction (j : ℕ) (hj : 0 < j) (hn : offset (j+1) ≤ n) :
    ∃ x : Fin n, x ∈ block n j ∧
      x.val+1 > min (width j - offset j) n := by
  have h := nonempty_width j
  have hu := visits j
  rw [advance] at hn
  refine ⟨⟨width j + offset j - 1,by omega⟩,?_,?_⟩
  · rw [bounds]
    dsimp
    omega
  · dsimp
    omega

/-- A concrete nonempty second block always witnesses the discrepancy. -/
theorem second :
    ∃ x : Fin (offset 2), x ∈ block (offset 2) 1 ∧
      x.val+1 > min (width 1 - offset 1) (offset 2) :=
  printed_subtraction 1 (by decide) le_rfl

end Geometric
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
