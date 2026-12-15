/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.MatrixAccess.KnownFrameSynth.MultiKnownQubitControl
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis

@[expose] public section

/-!
# Residual-unitary specification for multi-controlled synthesis

`Lemma7_8Legacy` records a residual-unitary formulation of approximate multi-controlled
single-qubit synthesis associated with [BarencoEtAl1995]. It requires a legal query-free program
whose controlled action is `U * V`, where the single-qubit residual `V` is within `π / 2^k` of
identity.

## Main definitions

* `Lemma7_8Legacy`: the residual-unitary specification with gate bound `(240 * (m + 1) + 20) *
  k`.

## References

* [Barenco et al., 1995, Section 7][BarencoEtAl1995]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace Qatlib.Concepts.CircuitImpl.SqrtApprox
open scoped Matrix.Norms.L2Operator
/-- The residual-unitary specification for approximate multi-controlled synthesis: a legal
query-free program applies `U * V` on the controlled branch, with `‖V - 1‖ ≤ π / 2^k` and
the stated linear-in-`k` gate bound. -/
def Lemma7_8Legacy : Prop :=
  ∀ (N m k : ℕ) (c : ℕ → Fin N) (t : Fin N),
    Set.InjOn c (Set.Iio m) → (∀ i < m, c i ≠ t) →
    ∀ (U : Matrix Bool Bool ℂ), U ∈ Matrix.unitaryGroup Bool ℂ →
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧
      gs.length ≤ (240 * (m + 1) + 20) * k ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      ∃ V : Matrix Bool Bool ℂ, V ∈ Matrix.unitaryGroup Bool ℂ ∧
        ‖(V - 1 : Matrix Bool Bool ℂ)‖ ≤ Real.pi / (2 ^ k : ℝ) ∧
        ∀ (x : Reg N) (φ : QState Bool),
          Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile gs)
              (multiWireState t x φ) =
            multiWireState t x
              (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) m then U * V else 1) φ)

end Qatlib.Concepts.CircuitImpl.SqrtApprox
