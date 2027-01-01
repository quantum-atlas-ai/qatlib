/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Prepare

@[expose] public section

/-!
# Actual rows before and after reversing the conditional preparation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Completion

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

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
variable {R : Rows D J A} {j₀ : J} {z : A}
variable {B P : Matrix (J × A) (J × A) ℂ}


/-- Prepare one joint label and apply the selected data operator. -/
def forward (G : I → Operator D) (B P : Matrix I I ℂ) [Fintype I] [DecidableEq I] :=
  select G * prepareRegister (B*P)

/-- Full row unitary with an arbitrary pair of auxiliary completions. -/
def row (G : I → Operator D) (B P : Matrix I I ℂ) [Fintype I] [DecidableEq I] :=
  prepareRegister Bᴴ * forward G B P

theorem row_unitary [Fintype I] [DecidableEq I] {G : I → Operator D}
    {B P : Matrix I I ℂ} (hg : ∀ i, G i ∈ Matrix.unitaryGroup _ ℂ)
    (hb : B ∈ Matrix.unitaryGroup _ ℂ) (hp : P ∈ Matrix.unitaryGroup _ ℂ) :
    row G B P ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (prepareRegister_unitary (adjoint_unitary hb))
    (mul_mem (select_unitary _ hg) (prepareRegister_unitary (mul_mem hb hp)))

theorem forward_entry [Fintype I] [DecidableEq I] (G : I → Operator D)
    (B P : Matrix I I ℂ) (x y : I) :
    entry (forward G B P) x y = (B*P) x y • G x := by
  ext i j
  simp [entry,forward,select,prepareRegister,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,mul_comm]

theorem reverse_entry [Fintype I] [DecidableEq I] (G : I → Operator D)
    (B P : Matrix I I ℂ) (x y : I) :
    entry (row G B P) x y = ∑ a, star (B a x) • entry (forward G B P) a y := by
  ext i j
  simp [entry,row,prepareRegister,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Matrix.sum_apply]

theorem raw_before (G : J × A → Operator D) (hb : IndicatorLaw R z B)
    (hp : PurifierLaw R j₀ z P) (x : J × A) :
    entry (forward G B P) x (j₀,z) =
      (B x (x.1,z) * P (x.1,z) (j₀,z)) • G x := by
  rw [forward_entry,joint hb hp]

theorem accepted_entry (G : J × A → Operator D) (hb : IndicatorLaw R z B)
    (hp : PurifierLaw R j₀ z P) (j : J) :
    entry (row G B P) (j,z) (j₀,z) = P (j,z) (j₀,z) •
      ∑ a, (star (B (j,a) (j,z)) * B (j,a) (j,z)) • G (j,a) := by
  rw [reverse_entry,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [raw_before G hb hp,smul_smul,smul_smul]
    exact congrArg (fun c : ℂ => c • G (j,a)) (by ring)
  · intro i _ hi
    exact Finset.sum_eq_zero fun a _ => by rw [hb.off (x:=(i,a)) hi,star_zero,zero_smul]
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.Completion
