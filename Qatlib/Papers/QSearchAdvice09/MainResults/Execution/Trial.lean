/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Readback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact verification, success, failure and the three source charges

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

/-- Lemma 3.1 for the measured and verified trial, for all initial masses
including 0 and 1. The zero-length case is used by Algorithm 3. Counts
are read directly from the valid instruction word and the final check. -/
theorem lemma_three_one (e : Layout n d) (a : Fin n) (U : Operator n)
    (hp : IsProbDist n p) (hs : Supplies a U p) (hu : U ∈ unitaryGroup (Fin n) ℂ)
    (k : ℕ) (x : Fin n) :
    let t := Real.sin ((2*(k:ℝ)+1) * Real.arcsin (Real.sqrt (p x))) ^ 2
    PreparedCircuitValid (preparedAAWord (slot e a) k) ∧
    result e a U k x (some x) = t ∧ result e a U k x none = 1-t ∧
    (∀ y, x ≠ y → result e a U k x (some y) = 0) ∧
    (charge e a k .forward,charge e a k .inverse,charge e a k .member) = (k+1,k,k+1) ∧
    charge e a k .forward + charge e a k .inverse + charge e a k .member = 3*k+2 := by
  have h := tallies e a k
  refine ⟨(implementation e hu a x k).1,?_,?_,fun y hy => ?_,h,?_⟩
  · simp [law e a U k x _ hu,chance_eq e hp hs,amplSuccessProb]
  · simp [law e a U k x _ hu,chance_eq e hp hs,amplSuccessProb]
  · simp [law e a U k x _ hu,hy]
  · simp only [amplQueryLedger,Prod.mk.injEq] at h
    omega

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
