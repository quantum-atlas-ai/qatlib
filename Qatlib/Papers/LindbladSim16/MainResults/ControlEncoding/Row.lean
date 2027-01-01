/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Encoder

@[expose] public section

/-!
# One use of selection between the joint encoder and its inverse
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

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (i : J) (w : A)

/-- E, the phased controlled table, then the same E in reverse. -/
def encodedRow : Gate (J × A) D :=
  prepareRegister (encodeUnitary R i w)ᴴ * select (table R) *
    prepareRegister (encodeUnitary R i w)

theorem encoded_unitary (hp : 0 < R.weight) :
    encodedRow R i w ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (mul_mem (prepareRegister_unitary (adjoint_unitary (encoder_unitary R hp i w)))
    (select_unitary _ (table_unitary R))) (prepareRegister_unitary (encoder_unitary R hp i w))

theorem encoded_eq :
    encodedRow R i w = prepareRegister (referenceP R i)ᴴ * R.circuit i w := by
  have he (B P : Matrix (J × A) (J × A) ℂ) :
      prepareRegister (I:=Fin D) (B*P) = prepareRegister B * prepareRegister P := by
    rw [prepareRegister,prepareRegister,prepareRegister,←Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  rw [encodedRow,encodeUnitary,canonical,Completion.row,forward,Matrix.conjTranspose_mul,he]
  simp only [Matrix.mul_assoc]

theorem raw_equivalence (hp : 0 < R.weight) :
    raw (encodedRow R i w) (i,w) = raw (R.circuit i w) (i,w) := by
  rw [encoded_eq,erase_auxiliary (adjoint_unitary (purify_unitary R hp i))]

/-- A purifier-only basis change commutes with the indicator-zero test. -/
theorem commute :
    indicator D (passed w : J × A → Bool) * prepareRegister (referenceP R i)ᴴ =
      prepareRegister (referenceP R i)ᴴ * indicator D (passed w : J × A → Bool) := by
  ext ⟨⟨j,a⟩,x⟩ ⟨⟨k,b⟩,y⟩
  rw [indicator,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : a=b
  · subst b
    simp [passed,mul_comm]
  · simp [prepareRegister,referenceP,Matrix.one_apply,Ne.symm h]

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
