/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Bit
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Extension
public import Qatlib.Concepts.Linear.Access.Lcu.SelectProduct

@[expose] public section

/-!
# Synthesize an address-dependent one-qubit gate at any data position

Only the address bits and one selected system bit take part in the
dense synthesis. The remaining bits are preserved without any charge.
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


variable (d : Fin D ≃ Reg n) (e : J ↪ Reg b) (i : Fin n)

/-- A local factor as an operator on the system in its prescribed basis. -/
def localGate (V : Matrix Bool Bool ℂ) : Operator D :=
  (wireGate n i V).submatrix d d

theorem focus_bits (z : Rest i) (a : J × Bool) :
    pair e d.toEmbedding (focus i J d (z,a)) =
      retain b (targetBit i z) (pair e digit a) := by
  change (regAppendEquiv b n).symm (e a.1,d (d.symm (joinBit i z a.2))) =
    retain b _ ((regAppendEquiv b 1).symm (e a.1,digit a.2))
  rw [Equiv.apply_symm_apply,retain_apply]
  rfl

variable [DecidableEq J]

theorem focus_matrix (V : J → Matrix Bool Bool ℂ) (a c : Rest i × (J × Bool)) :
    select (fun j => localGate d i (V j)) (focus i J d a) (focus i J d c) =
      ((1 : Matrix (Rest i) (Rest i) ℂ) ⊗ₖ select V) a c := by
  rw [Matrix.kronecker_apply,Matrix.one_apply]
  simp only [select,Matrix.of_apply,focus,Equiv.coe_fn_mk,localGate,Matrix.submatrix_apply,
    Equiv.apply_symm_apply,wireGate_apply,joinBit_same,joinBit_at]
  by_cases h : a.1 = c.1 <;> by_cases k : a.2.1 = c.2.1 <;> simp [h,k]

/-- Direct elementary synthesis of a table of one-qubit rotations.
The count is polynomial in the table size for binary addresses. -/
theorem local_selection [Fintype J] (V : J → Matrix Bool Bool ℂ)
    (hv : ∀ j, V j ∈ Matrix.unitaryGroup _ ℂ) :
    Compiles (pair e d.toEmbedding) (select (fun j => localGate d i (V j))) (denseCost (b+1)) :=
  (dense (pair e digit) (by omega) (select_unitary V hv)).lift (focus i J d)
    (fun z => retain b (targetBit i z)) (fun z => (target_place i z).retain b)
    (focus_bits d e i) (focus_matrix d i V)

end Qatlib.Papers.LindbladSim16.MainResults.Native
