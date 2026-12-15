/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Learning.RiskEstimation.PolyRotation.PolyRotationFigTwoModelCorrected

@[expose] public section

/-!
# Specification of corrected Figure 2 rotations

This module defines `PolyRotationFigTwoCorrected`, combining polynomial-angle reconstruction,
basis-state circuit semantics, exact word length, and a polynomial gate bound.

The polynomial payoff-rotation setting is described in [WoernerEgger2019].

## Main statements

* `PolyRotationFigTwoCorrected`: The proposition that the corrected Figure 2 program realizes
  every polynomial angle of degree at most `k` on clean-work inputs, with the stated exact cost
  and bound `31 * (k + 1) * n ^ (k + 1)` for `n ≥ 1`.

## References

* [Woerner and Egger, 2019][WoernerEgger2019]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
noncomputable section
namespace Qatlib.Concepts.RiskEstimation.PolyRotation

open Matrix

/-- The proposition that the corrected Figure 2 program realizes every polynomial angle of
degree at most `k` on clean-work inputs, with the stated exact cost and bound `31 * (k + 1)
* n ^ (k + 1)` for `n ≥ 1`. -/
def PolyRotationFigTwoCorrected : Prop :=
  ∀ (n k : ℕ) (p : Polynomial ℝ), p.natDegree ≤ k →
    let g : Reg n → ℝ := fun y => p.eval (figTwoRegEval y : ℝ)
    let embed : Reg n → Bool → Reg (n+1+(n-1)) :=
      fun x b => (multiKnownSplit n).symm ((x, b), fun _ => false)
    ((∀ x : Reg n, figTwoProgramAngle k g x = p.eval (figTwoRegEval x : ℝ))) ∧
    (∀ x : Reg n,
      Run (1 : Matrix (Reg (n+1+(n-1))) (Reg (n+1+(n-1))) ℂ)
        (reflectionCompile (figTwoProgramCorrected k g))
        (Ket (embed x false)) =
      ∑ b : Bool,
        ((qubitEulerRotation (p.eval (figTwoRegEval x : ℝ))) *ᵥ Ket false) b •
          Ket (embed x b)) ∧
    ((figTwoProgramCorrected k g).length = ((figTwoTerms (n := n) k).map (fun l => multiKnownCost l.length)).sum) ∧
    (1 ≤ n → (figTwoProgramCorrected k g).length ≤ 31 * (k+1) * n^(k+1))

end Qatlib.Concepts.RiskEstimation.PolyRotation
