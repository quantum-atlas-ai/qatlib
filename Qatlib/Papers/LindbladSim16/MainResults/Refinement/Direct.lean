/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Stage

@[expose] public section

/-!
# Compiling refined preparations and selections on a tagged alphabet
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Refinement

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


open Qatlib.Papers.LindbladSim16.MainResults.Completion

variable {H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]

variable {G : J × A → Operator D} {B : J → Matrix A A ℂ} {P : Matrix J J ℂ}
variable {j₀ : J} {z : A}
variable {U : I × H → Operator D} {C : I → Matrix H H ℂ} {Q : Matrix I I ℂ}
variable {i₀ : I} {w : H}

variable {R : Rows D I H}

variable (h : Models G B P j₀ z R i₀ w)
variable (hG : ∀ x, G x ∈ Matrix.unitaryGroup _ ℂ)
  (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ) (hP : P ∈ Matrix.unitaryGroup _ ℂ)

variable {e : J × A ↪ Reg b} {d : Fin D ↪ Reg n}
variable {V : Gate (J × A) D}

theorem compile_op (hb : Compiles e (select B) u)
    (hp : Compiles e (P ⊗ₖ (1 : Matrix A A ℂ)) v)
    (hg : Compiles (pair e d) (select G) g) :
    Compiles (pair e d) (operation G B P) (2*u+v+g) := by
  rw [operation,Completion.row,forward]
  exact Native.Compiles.increase _
    (((hb.adjoint (compiled_unitary hb)).left d).mul (hg.mul ((hb.mul hp).left d))) (by omega)

omit [DecidableEq I] [DecidableEq H] in
theorem compile_stage (hc : Compiles (pair e d) V g) (hs : R.weight^1 ≤ 4) :
    Compiles (pair (Native.tape e 1) d) (stage R V 1) (1*g + Native.denseCost 1) := by
  have hu := nonnegativePrepare_unitary _ false
    (amplitude_nonneg (dilution_nonneg R 1))
    (amplitude_sq (dilution_nonneg R 1) (dilution_le R hs))
  exact (hc.series 1).fresh ((Native.dense Native.digit (by decide) hu).left d)

omit [DecidableEq I] [DecidableEq H] in
theorem compile_full (he : Tagged e j₀ z)
    (hc : Compiles (pair e d) V g) (hs : R.weight^1 ≤ 4) :
    Compiles (pair (Native.tape e 1) d)
      (full (stage R V 1) (initial j₀ z 1) (success z 1)) (Native.fullCost g 1) := by
  have hv := compile_stage hc hs
  have hu := hv.adjoint (compiled_unitary hv)
  have hi := he.initial.left d
  have hx := he.success.left d
  have hg := (global_sign e).left d
  rw [Native.source_signs]
  exact Native.Compiles.increase _ (hg.mul ((((hv.mul hi).mul hu).mul hx).mul hv)) (by
    unfold Native.fullCost
    omega)

include h hG hB hP in
/-- Charge the preparation words, their inverse calls, and the
physical data-selection list, along with every clean initialization. -/
theorem Models.power (d : Fin D ≃ Reg n) (he : Tagged e j₀ z)
    (hb : Compiles e (select B) u)
    (hq : Compiles e (P ⊗ₖ (1 : Matrix A A ℂ)) v)
    (hg : Compiles (pair e d.toEmbedding) (select G) g)
    (hp : 0 < R.weight) (hs : R.weight^1 ≤ 4) (k : ℕ) :
    Realized d (k*(b+1)) ((simulated R i₀ w hp hs).map^k)
      (k*(b+1)+k*Native.fullCost (2*u+v+g) 1) := by
  have hu := compile_full he (compile_op hb hq hg) hs
  have hm := Native.realize_power _ (initial j₀ z 1) d (Native.tape e 1) hu k
  rw [Native.space_eq,Native.space_eq,one_mul] at hm
  rw [←h.physical hG hB hP hp hs]
  exact hm

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
