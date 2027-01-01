/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Row

@[expose] public section

/-!
# Both conjugated reflections in the encoded control basis
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Completion

variable {I : Type} [Fintype I] [DecidableEq I]

theorem projected (U : Gate I D) (z : I) (p : I → Bool) :
    accepted U z p = raw (indicator D p * U) z := by
  have he : branch U z p = (fun a => entry (indicator D p * U) a z) := by
    funext a
    ext j k
    cases h : p a <;> simp [branch,entry,indicator_mul,h]
  rw [accepted,he,raw_eq]

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (i : J) (w : A)

theorem accepted_equivalence (hp : 0 < R.weight) :
    accepted (encodedRow R i w) (i,w) (passed w) =
      accepted (R.circuit i w) (i,w) (passed w) := by
  rw [projected,projected,encoded_eq,← Matrix.mul_assoc,commute,
    Matrix.mul_assoc,erase_auxiliary (adjoint_unitary (purify_unitary R hp i))]

/-- Each controlled selection is immediately preceded by E and
followed by its inverse, including when run backwards. -/
def encodedBatch (r : ℕ) : Gate (Tape J A r) D :=
  fresh (series (encodedRow R i w) r) (dilute D (R.root^r / 2))

theorem batch_legal (hp : 0 < R.weight) (hw : R.weight^r ≤ 4) :
    encodedBatch R i w r ∈ Matrix.unitaryGroup _ ℂ :=
  fresh_unitary (series_unitary (encoded_unitary R i w hp) _)
    (dilute_unitary _ (dilution_nonneg R r) (dilution_le R hw))

/-- Reversing the complete encoding at both tests leaves exactly the
same physical output after the last ancillary trace. -/
theorem output (hp : 0 < R.weight) (hw : R.weight^r ≤ 4) :
    raw (full (encodedBatch R i w r) (initial i w r) (success w r)) (initial i w r) =
      (simulated R i w hp hw).map := by
  apply same_output (batch_legal R i w hp hw) (batch_unitary R i w hp hw)
  · rw [encodedBatch,batch,initial,raw_fresh,raw_fresh,raw_series,raw_series,
      raw_equivalence R i w hp]
  · unfold success
    rw [encodedBatch,batch,initial,accepted_fresh,accepted_fresh,
      accepted_series,accepted_series,accepted_equivalence R i w hp]

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
