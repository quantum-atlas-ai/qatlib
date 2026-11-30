/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.MatrixAccess.MatrixBackend.DyadicPhaseInput
import Qatlib.Concepts.MatrixAccess.MatrixBackend.FlaggedLocalSynthesis
import Qatlib.Concepts.MatrixAccess.MatrixBackend.FiniteWordBudget
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Matrix backend consumer

Test non-axis complex phase data, a frame with a nonzero off-diagonal range
entry, two actual finite-gate substitutions, and allocation followed by
addressed gates, readout and release.
-/

set_option warningAsError true
set_option autoImplicit false

namespace QatlibTests.MatrixBackendConsumer

open Matrix
open Qatlib.Concepts.MatrixAccess.MatrixBackend
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.MatrixAccess.MatrixBackend.LifoAllocator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Both signed coordinates contribute to this input phase. -/
example :
    ‖gaussianRatComplex (dyadicPhase 2 5 (-12) 16)‖ = 1 ∧
    ‖gaussianRatComplex (dyadicPhase 2 5 (-12) 16) - (⟨-3, 4⟩ : ℂ) / 5‖ ≤ 1 / 512 := by
  let z : ℂ := ⟨-3, 4⟩
  have hn : ‖z‖ = 5 := by
    have hs : ‖z‖ ^ 2 = 25 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num [z]
    nlinarith [norm_nonneg z]
  have hd : dyadicComplex 2 (-12) 16 = z := by
    apply Complex.ext <;>
      norm_num [dyadicComplex, dyadicValue, gaussianRatComplex, z, ← Complex.ofReal_ratCast]
  have h := dyadic_phase_error 2 5 (-12) 16 z 5 0 (by norm_num) (by rw [hn])
    (by norm_num) (by rw [hd, sub_self, norm_zero])
  norm_num [hn, z] at h ⊢
  exact h

/-- A one-column frame whose range is neither of the coordinate axes. -/
private def obliqueFrame : Matrix Bool (Fin 1) ℂ :=
  fun b _ => ((if b then (4 : ℝ) / 5 else 3 / 5 : ℝ) : ℂ)

/-- The rational column has unit Euclidean norm. -/
private theorem oblique_frame_isometry : IsIsometry obliqueFrame := by
  ext i j : 1
  fin_cases i
  fin_cases j
  norm_num [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, obliqueFrame,
    Matrix.one_apply, RCLike.star_def, ← Complex.ofReal_mul, ← Complex.ofReal_add]

/-- The actual local synthesis has an off-diagonal success coefficient of `12/25`. -/
example :
    (∃ gs : List (ReflectionGate 5), reflectionLegal gs ∧
      gs.length ≤ 128 * (2 + 1) ^ 2 * 4 ^ 2 ∧
      QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length) ∧
    registerFrameFilter (finTwoArrowEquiv Bool).symm obliqueFrame
      ((finTwoArrowEquiv Bool).symm (false, false))
      ((finTwoArrowEquiv Bool).symm (false, true)) = ((12 / 25 : ℝ) : ℂ) := by
  obtain ⟨⟨gs, hl, hb, hq, hg, _⟩, hc⟩ :=
    frame_filter_clean_local_synthesis (finTwoArrowEquiv Bool).symm
      obliqueFrame oblique_frame_isometry
  refine ⟨⟨gs, hl, hb, hq, hg⟩, (hc false true).trans ?_⟩
  norm_num [rangeProjector, Matrix.mul_apply, Fin.sum_univ_one, obliqueFrame, RCLike.star_def,
    ← Complex.ofReal_mul]

/-- Two legal gates on the same nonempty register give an exact substitution with two
emitted gates and a nonempty physical execution. -/
example :
    let word : List FiniteGateCode := [.h 0, .x 0]
    ‖segmentMatrix 1 word - segmentMatrix 1 [.x 0] * segmentMatrix 1 [.h 0]‖ ≤ 0 ∧
    IsUnitaryCircuit (finiteCodeCircuit 1 word) ∧
    QueryCount (finiteCodeCircuit 1 word) = 0 ∧ GateCount (finiteCodeCircuit 1 word) = 2 := by
  let code (b : Bool) : FiniteGateCode := if b then .x 0 else .h 0
  have hlegal (b : Bool) : finiteWordLegal 1 [code b] = true := by cases b <;> decide
  have h := finite_word_substitution 1 [false, true]
    (fun b => segmentMatrix 1 [code b]) (fun b => [code b]) (fun _ => 0)
    (fun b _ => segment_matrix_unitary 1 [code b] (hlegal b))
    (fun b _ => hlegal b) (fun b _ => by simp)
  simpa [code] using h

/-- Global sign remains observable after coherent control on a two-level data register. -/
example : conjugationMap (controlledMatrix (1 : Matrix Bool Bool ℂ)) ≠
    conjugationMap (controlledMatrix (-1 : Matrix Bool Bool ℂ)) :=
  (controlled_conjugation_distinguishes_sign Bool).2

end

/-- An accepted trace with one controlled gate and one measured bit has peak
two and releases both wires. -/
example :
    executeWithPeak [.allocate 2, .gate [0, 1] (.cx 0 1), .measure 1 true, .release [0, 1]]
      HCNativeAllocatorState.empty =
    some (⟨[], [1, 0], 2⟩,
      [.zero 0, .zero 1, .gate (.cx 0 1), .measure 1 true, .discard 0, .discard 1], 2) := by
  decide

#print axioms dyadic_quantization
#print axioms complex_dyadic_quantization
#print axioms phase_normalization_error
#print axioms dyadic_phase_error
#print axioms quantized_phase_error
#print axioms frame_filter_clean_local_synthesis
#print axioms controlled_conjugation_distinguishes_sign
#print axioms no_channel_only_control
#print axioms segment_matrix_unitary
#print axioms segment_matrix_flatten
#print axioms segment_matrix_run
#print axioms finite_word_substitution
#print axioms reference_trace_budget
#print axioms clean_embedding_substitution
#print axioms execute_with_peak_sound
#print axioms execute_with_peak_bounds_prefix

end QatlibTests.MatrixBackendConsumer
