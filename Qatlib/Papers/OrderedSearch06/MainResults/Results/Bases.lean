/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Four.Feasible
public import Qatlib.Papers.OrderedSearch06.MainResults.Three.Feasible
public import Qatlib.Papers.OrderedSearch06.MainResults.Recursion.Cost

@[expose] public section

/-!
# The two-, three- and four-query positive rows as measured circuits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Results

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n : ℕ}
open Recursion
open Real (logb)

/-- A prepared query circuit reaches the exact folded answer for every
translate of the ordered oracle. -/
def measured (b k : ℕ) [NeZero b] : Prop :=
  ∃ p : ℕ → Fin b → ℂ,
    IsUnitaryCircuit (tiPolynomialPreparedWord b k p) ∧
    QueryCount (tiPolynomialPreparedWord b k p) = k ∧
    GateCount (tiPolynomialPreparedWord b k p) = k+1 ∧
    ∀ j : Fin (2*b),
      MeasureProb (Run (PhaseOracle (ospBit b j)) (tiPolynomialPreparedWord b k p) (Ket 0))
        (tiFoldedEvent b (ospFun b j)) = 1

/-- The first three positive table entries give actual measured words
starting at a fixed computational basis state. -/
theorem rows : measured 6 2 ∧ measured 56 3 ∧ measured 605 4 :=
  ⟨laurent_exact_insertion _ _ Certificate.small_6,
    laurent_exact_insertion _ _ Three.program,laurent_exact_insertion _ _ Four.program⟩

/-- The base used for the scalable bound in Eq. (40). -/
def base : ExactThresholdRoutine 605 := procedure Four.feasible

/-- Each invocation of this base uses four physical comparisons, including
when several requested locations coincide with the known sentinel. -/
theorem block (o : Fin n → Bool) (f : Fin 605 → ℕ) (t : Fin 605)
    (he : ∀ i, paddedComparisons o (f i) = decide (i < t)) :
    let m := machine Four.feasible
    let c := Blocks.compile n f m.circuit
    let v := TensorState (Ket (0 : Fin (n+1))) m.start
    let w := Run (Blocks.oracle 605 o) c v
    IsUnitaryCircuit c ∧ QueryCount c = 4 ∧ GateCount c = 17 ∧ Normalized w ∧
      MeasureProb w (Finset.univ ×ˢ gapOutcomes (by decide : 0 < 605) t) = 1 ∧
      base.run (fun i => paddedComparisons o (f i)) = t :=
  physical Four.feasible o f t he

end Qatlib.Papers.OrderedSearch06.MainResults.Results
