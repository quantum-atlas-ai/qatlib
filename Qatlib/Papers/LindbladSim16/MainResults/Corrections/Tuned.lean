/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Timing
public import Qatlib.Papers.LindbladSim16.MainResults.Corrections.Higher

@[expose] public section

/-!
# Contradictions at the stated success setting

The one-qubit scalar example is supplied as a width-one unitary list.
Even with the corrected tuning, its second power violates Eq. (79).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Corrections

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Tuning

/-- A width-one list with a single unitary and real coefficient. -/
def identityTerm (b : ℝ) : Terms 2 1 := ⟨fun _ => b,fun _ => 1,fun _ => one_mem _⟩

/-- The identity Hamiltonian and a vanishing jump row. -/
def scalarLists : Lists 2 1 1 where
  energy := identityTerm 1
  hermitian := by simp [Terms.op,identityTerm]
  jumps _ := identityTerm 0

theorem scalar_spec : scalarLists.spec = scalar := by
  simp [Lists.spec,scalarLists,scalar,Terms.op,identityTerm]

theorem scalar_scale : scalarLists.scale = 1 := by
  simp [Lists.scale,Lists.h,Lists.v,Lists.c,scalarLists,identityTerm,coefficientMass]

theorem scalar_mass : scalarLists.h = 1 := by
  simp [Lists.h,scalarLists,identityTerm,coefficientMass]

theorem scalar_weight {t : ℝ} (ht : 0 ≤ t) :
    (scalarLists.rows t).weight = denominator 1 1 t := by
  rw [Lists.weight_eq _ ht,scalar_scale,scalar_mass]
  rfl

/-- The printed root does not set the one-step circuit parameter to 1/4. -/
theorem printed_parameter :
    1 / (scalarLists.rows (printed scalarLists.scale scalarLists.h 4)).weight = 4/9 := by
  rw [scalar_scale,scalar_mass,scalar_weight]
  · exact equation70_false.2.1
  · rw [equation70_false.1]
    norm_num

/-- Even at the correct quarter setting the second-order terms alone
do not bound the accumulated defect in Eq. (79). -/
theorem tuned_defect :
    ∃ t : ℝ, 0 < t ∧ (1/(scalarLists.rows t).weight)^2 = 1/4 ∧
      2*(t*scalarLists.scale)^2 < ‖errorGram (scalarLists.spec.kraus t) 2‖ := by
  have h : 0 < scalarLists.scale := scalar_scale.symm ▸ zero_lt_one
  have ht := scalarLists.duration_pos h (show 0 < 2 by decide)
  refine ⟨_,ht,scalarLists.quarter h (by decide),?_⟩
  rw [scalar_spec,scalar_scale,← scalar_size]
  exact equation79_false ht

end Qatlib.Papers.LindbladSim16.MainResults.Corrections
