/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Control

@[expose] public section

/-!
# Explicit matrices for both row preparations and the phase selection

Zero-mass rows are bypassed by both matrices exactly as in the physical
one-step circuit.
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


variable {A : Type} [Fintype A] [DecidableEq A] (R : Rows D J A)

/-- Indicator preparation inside each row. -/
def prep (z : A) (j : J) : Matrix A A ℂ :=
  if 0 < R.mass j then coefficientPrepare (R.coeff j) z else 1

/-- Selection with scalar phases and every zero-mass row included. -/
def branchGate (j : J) (a : A) : Operator D :=
  if 0 < R.mass j then phaseAbsorbed (R.coeff j) (R.gate j) a else 1

theorem prep_unitary (z : A) (j : J) : prep R z j ∈ Matrix.unitaryGroup _ ℂ := by
  rw [prep]
  split
  · exact coefficientPrepare_unitary _ _ ‹0 < R.mass j›
  · exact one_mem _

omit [DecidableEq A] in
theorem branch_string (d : Fin D ≃ Reg n) (hr : ∀ j a, IsString d (R.gate j a))
    (j : J) (a : A) : IsString d (branchGate R j a) := by
  rw [branchGate]
  split
  · exact (hr j a).phase _
  · exact IsString.one _

theorem row_rule (z : A) (j : J) :
    R.row z j = prepareRegister ((prep R z j)ᴴ) * select (branchGate R j) *
      prepareRegister (prep R z j) := by
  rw [Rows.row,prep,←prep_adjoint]
  by_cases h : 0 < R.mass j
  · rw [ite_eq_left h,ite_eq_left h]
    have he : branchGate R j = phaseAbsorbed (R.coeff j) (R.gate j) := by
      funext a
      exact ite_eq_left h
    rw [he]
    rfl
  · have he : branchGate R j = fun _ => 1 := by
      funext a
      exact ite_eq_right h
    rw [ite_eq_right h,ite_eq_right h,he,select_one,prepareRegister,
      Matrix.one_kronecker_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_mul]

variable [Fintype J] [DecidableEq J]

/-- Selection on the joint address and its two surrounding address-only
operations. -/
theorem mux (z : A) :
    control (R.row z) =
      prepareRegister ((select (prep R z))ᴴ) *
      select (fun x : J × A => branchGate R x.1 x.2) *
      prepareRegister (select (prep R z)) := by
  rw [show R.row z = _ from funext (row_rule R z),control_mul,control_mul,
    control_prepare,control_select,control_prepare,select_conjTranspose]

end Qatlib.Papers.LindbladSim16.MainResults.Native
