/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Pauli

@[expose] public section

/-!
# Regroup nested selection controls without moving physical bits

These matrix identities separate operations that use only the two
address registers from operations that also involve the system.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP


variable {A : Type} [DecidableEq J] [DecidableEq A]

/-- The nested matrix with row, indicator and system labels reassociated. -/
def control (P : J → Gate A D) : Gate (J × A) D :=
  (select P).submatrix (Equiv.prodAssoc J A (Fin D)) (Equiv.prodAssoc J A (Fin D))

omit [DecidableEq A] in
theorem control_mul [Fintype J] [Fintype A] (P Q : J → Gate A D) :
    control (fun j => P j * Q j) = control P * control Q := by
  rw [control,control,control,Matrix.submatrix_mul_equiv,select_mul]

omit [DecidableEq A] in
theorem control_prepare (M : J → Matrix A A ℂ) :
    control (fun j => prepareRegister (I:=Fin D) (M j)) = prepareRegister (select M) := by
  ext ⟨⟨j,a⟩,x⟩ ⟨⟨k,c⟩,y⟩
  rw [control,Matrix.submatrix_apply,prepareRegister,Matrix.kronecker_apply]
  by_cases h : j=k <;> simp [select,h,prepareRegister]

theorem control_select (U : J → A → Operator D) :
    control (fun j => select (U j)) = select (fun u : J × A => U u.1 u.2) := by
  ext ⟨⟨j,a⟩,x⟩ ⟨⟨k,c⟩,y⟩
  by_cases h : j=k <;> simp [control,select,h]

omit [DecidableEq A] in
theorem prep_adjoint (M : Matrix A A ℂ) :
    (prepareRegister (I:=Fin D) M)ᴴ = prepareRegister Mᴴ := by
  rw [prepareRegister,prepareRegister,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

/-- The purifier preparation has the original system and indicator as
idle spectators. -/
theorem row_control [Fintype J] [Fintype A] (R : Rows D J A) (j₀ : J) (z : A) :
    R.circuit j₀ z = control (R.row z) *
      prepareRegister (nonnegativePrepare R.mu j₀ ⊗ₖ (1 : Matrix A A ℂ)) := by
  unfold Rows.circuit
  dsimp only
  rw [Matrix.reindex_apply,Equiv.symm_symm]
  unfold control
  rw [←Matrix.submatrix_mul_equiv _ _ (Equiv.prodAssoc J A (Fin D))
    (Equiv.prodAssoc J A (Fin D)) (Equiv.prodAssoc J A (Fin D))]
  refine congrArg ((select (R.row z)).submatrix (Equiv.prodAssoc J A (Fin D))
    (Equiv.prodAssoc J A (Fin D)) * ·) ?_
  ext ⟨⟨j,a⟩,x⟩ ⟨⟨k,c⟩,y⟩
  by_cases ha : a = c <;> by_cases hx : x = y <;>
    simp [prepareRegister,ha,hx]

end Qatlib.Papers.LindbladSim16.MainResults.Native
