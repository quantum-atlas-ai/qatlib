/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Slots

@[expose] public section

/-!
# Isolate the two outstanding address-only preparation prices

Every assumption is a bound on a legal native program on the declared
record code. Inverse preparation, phased selection and all data-dependent
gates are charged in the conclusion.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Addressed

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

open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup Small vacant)

variable {c h k : ℕ} {A : Type}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- The two ordinary address-only synthesis obligations. -/
def Prepares (r h u v : ℕ) : Prop :=
  let C := Truncation.compressed R z r h
  let e := code R z r h
  Compiles e (select (prep C (vacant z r h))) u ∧
    Compiles e (nonnegativePrepare C.mu (vacant z.1 r h) ⊗ₖ
      (1 : Matrix (Small z r h) (Small z r h) ℂ)) v

/-- A finite explicit price always exists, although this dense fallback
can be exponential in the number of bits. -/
theorem dense_prepare (hc : R.coeff z.1 z.2 = 1) (r h : ℕ) :
    Prepares R z r h (denseCost (bits z r h)) (denseCost (bits z r h)) := by
  let C := Truncation.compressed R z r h
  have hb : 0 < bits z r h := by unfold bits; omega
  refine ⟨dense _ hb (select_unitary _ (prep_unitary C _)),dense _ hb ?_⟩
  exact Matrix.kronecker_mem_unitary
    (nonnegativePrepare_unitary _ _ C.mu_nonneg
      (C.mu_sq (Truncation.compressed_pos R z hc r h))) (one_mem _)

variable {u v : ℕ}

/-- Elementary implementation of the complete compressed row and both
preparation costs on the same physical address encoding. -/
theorem row (d : Fin D ≃ Reg n) (hp : ∀ j a, IsString d (R.gate j a))
    (hc : R.coeff z.1 z.2 = 1) (hg : R.gate z.1 z.2 = 1)
    (hs : Prepares R z r h u v) :
    let C := Truncation.compressed R z r h
    Compiles (pair (code R z r h) d.toEmbedding)
      (C.circuit (vacant z.1 r h) (vacant z r h))
      (2*u+v+h*readCost n (Fintype.card (Bool × J × A))) := by
  intro C
  have hi := select_unitary (prep C (vacant z r h)) (prep_unitary C _)
  have h₁ := hs.1.left d.toEmbedding
  have h₂ := (hs.1.adjoint hi).left d.toEmbedding
  have h₃ := hs.2.left d.toEmbedding
  have h₄ := slots R z d hp hc hg r h
  rw [row_control,mux]
  exact Compiles.increase _ (((h₂.mul h₄).mul h₁).mul h₃) (by omega)

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
