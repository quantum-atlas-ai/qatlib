/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.Reflections.EffectiveSpectralGapContracts
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Zero-witness counterexample to an effective-gap contract

Proves `effectiveSpectralGap_contract_false` using empty row and ordinary-column spaces, leaving
a single isolated root vertex. The uncorrected contract permits the zero witness, so its overlap
premise holds while the asserted zero-energy root-mass bound fails.

This example explains the nonzero-witness condition in the corrected effective-gap formulation
related to [Reichardt2011].

## Main statements

* `effectiveSpectralGap_contract_false`: the contract without a nonzero-witness premise is
  false.

## References

* [Reichardt, 2011][Reichardt2011]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
namespace Qatlib.Concepts.QueryComplexity.Reflections
open Matrix
open scoped BigOperators

/-- The uncorrected proposition `EffectiveSpectralGap` is false because it allows a zero
witness. -/
theorem effectiveSpectralGap_contract_false : ¬ EffectiveSpectralGap := by
  classical
  intro h
  let V : Matrix (Empty ⊕ (Unit ⊕ Empty)) (Fin 1) ℂ := fun _ _ => 1
  have hVi : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry V := by
    unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
    ext i j
    fin_cases i
    fin_cases j
    simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hVc : V*Vᴴ = 1 := by
    ext p q
    rcases p with p | p
    · exact p.elim
    rcases p with p | p
    · rcases q with q | q
      · exact q.elim
      rcases q with q | q
      · cases p
        cases q
        simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · exact q.elim
    · exact p.elim
  have hAdj : effectiveGapAdjacency (0 : Matrix Empty Empty ℂ) (0 : QState Empty) = 0 := by
    ext p q
    rcases p with p | p
    · exact p.elim
    rcases p with p | p
    · rcases q with q | q
      · exact q.elim
      rcases q with q | q
      · rfl
      · exact q.elim
    · exact p.elim
  have heig : effectiveGapAdjacency (0 : Matrix Empty Empty ℂ) (0 : QState Empty)*V =
      V*Matrix.diagonal (fun _ : Fin 1 => ((0 : ℝ) : ℂ)) := by simp [hAdj]
  have hb := h Empty Empty (0 : Matrix Empty Empty ℂ) (0 : QState Empty) (0 : QState Empty)
    1 (by norm_num) (by simp) (by simp [Qatlib.Foundations.PureStateMath.Inner]) 0 (by norm_num) 1 V (fun _ => 0) hVi hVc heig
  norm_num [V] at hb

end Qatlib.Concepts.QueryComplexity.Reflections
