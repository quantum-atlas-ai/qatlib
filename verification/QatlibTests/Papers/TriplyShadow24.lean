/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.TriplyShadow24.BellCut
public import Qatlib.Papers.TriplyShadow24.UnionTail
import Mathlib.Tactic.NormNum

/-!
# Independent Bell and confidence consumers

The measured product instance uses a one-qubit Bell pair. The confidence
instance uses two queries on a common tape.
-/

@[expose] public noncomputable section

namespace QatlibTests.TriplyShadow24

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.HHLManyBody22.HomOverlap
open Qatlib.Papers.ExpLearnHuang21
open Qatlib.Papers.TwoCopyEval25.MainResults
open Qatlib.Papers.TriplyShadow24.BellCut
open Qatlib.Papers.TriplyShadow24.UnionTail
open scoped Kronecker Classical

set_option autoImplicit false

/-- The one-qubit Bell analyzer pairs the unknown input with the mimicking input. -/
theorem one_pair (word : PauliWord 1) (state mimic : Matrix (Reg 1) (Reg 1) ℂ) :
    (∑ bits : HomBits 1, (pairedScore word bits : ℂ) *
      (pairedAnalyzer 1 * (state ⊗ₖ mimic) * (pairedAnalyzer 1)ᴴ) bits bits) =
      (pauliWordOp 1 word * state).trace * (pauliWordOp 1 word * mimic).trace :=
  paired_product word state mimic

/-- Two queries can share every sample in the tape and still have the stated
simultaneous confidence from their individual failure bounds. -/
theorem paired_queries {X : Type} [Fintype X] {length : ℕ} (law : FinDist X)
    (good : Fin 2 → (Fin length → X) → Prop)
    (failure : ∀ i, law.probEvent (fun tape => ¬ good i tape) ≤ (1 / 200 : ℝ)) :
    (99 / 100 : ℝ) ≤ law.probEvent (fun tape => ∀ i, good i tape) := by
  refine joint_success law (by decide) good fun i => ?_
  have h := failure i
  norm_num at h ⊢
  exact h

end QatlibTests.TriplyShadow24
