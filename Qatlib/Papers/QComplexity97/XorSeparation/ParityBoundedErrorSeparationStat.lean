/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Classes.UniformBqp.BvParityBound.ParityAverageSuccessBoundStat
public import Qatlib.Papers.QComplexity97.XorSeparation.ParityOracleSeparationRestricted
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.ClassicalQuery

@[expose] public section

/-!
# Statement of bounded-error parity separation

This module defines `ParityBoundedErrorSeparation`, packaging a randomized classical lower bound
and an exact quantum recovery guarantee for the parity-secret problem of
[BernsteinVazirani1997]. The classical requirement concerns query-tree distributions with
success probability at least `2 / 3` on every secret, and the quantum requirement specifies the
circuit, initial state, query count, and measurement event.

## Main statements

* `ParityBoundedErrorSeparation`: combines the classical bound `n ≤ T` with a normalized unitary
  one-query circuit that measures the secret register correctly with probability `1`.

## References

* [Bernstein and Vazirani, 1997][BernsteinVazirani1997]
-/

open Qatlib.Concepts.QueryComplexity.DegreeMethod.BoolQueryTree
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.UniformBqp.BvParityBound
open Qatlib.Concepts.QueryWordCore.QueryMachinery

set_option autoImplicit false
namespace Qatlib.Papers.QComplexity97.XorSeparation
open Qatlib

/-- The conjunction of an `n`-query lower bound for randomized classical parity-secret recovery
with success at least `2 / 3` on every secret and a normalized unitary one-query circuit
that recovers every secret with measurement probability `1` [BernsteinVazirani1997]. -/
def ParityBoundedErrorSeparation : Prop :=
  (∀ (n T : ℕ) (P : PMF (BoolQueryTree (Reg n) (Reg n))),
    BoolQueryTree.BoundedQueries P T →
    (∀ k : Reg n, (2 : ℝ) / 3 ≤
      (BoolQueryTree.SuccessProb P (bvCharBit k) (fun output => output = k)).toReal) →
    n ≤ T)
  ∧ (∀ n : ℕ,
    IsUnitaryCircuit (bvOneCallCircuit n) ∧
    Normalized (TensorState (Ket (ZeroStr n)) Minus) ∧
    QueryCount (bvOneCallCircuit n) = 1 ∧
    ∀ k : Reg n,
      MeasureProb
        (Run (BitOracleOn (bvCharBit k)) (bvOneCallCircuit n)
          (TensorState (Ket (ZeroStr n)) Minus))
        ({k} ×ˢ (Finset.univ : Finset Bool)) = 1)

end Qatlib.Papers.QComplexity97.XorSeparation
