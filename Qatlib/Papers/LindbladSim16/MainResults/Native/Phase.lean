/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Terms

@[expose] public section

/-!
# Charge the phase table and the product gates on the same control bits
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


variable [Fintype J] [DecidableEq J]

theorem diagonal_unit (z : J → ℂ) (h : ∀ j, star (z j) * z j = 1) :
    Matrix.diagonal z ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hi : i = j
  · subst j
    simpa [Complex.star_def] using h i
  · simp [hi]

theorem phase_table (z : J → ℂ) (V : J → Operator D) :
    select (fun j => z j • V j) =
      (Matrix.diagonal z ⊗ₖ (1 : Operator D)) * select V := by
  have he : Matrix.diagonal z ⊗ₖ (1 : Operator D) = select (fun j => z j • (1 : Operator D)) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [Matrix.kronecker_apply]
    by_cases h : i = j
    · subst j; simp [select]
    · simp [h,select]
  rw [he,select_mul]
  simp only [Matrix.smul_mul,Matrix.one_mul]

/-- The b address bits control a full selection over tensor products,
including a separately compiled arbitrary scalar phase for each row. -/
theorem select_terms (d : Fin D ≃ Reg n) (e : J ↪ Reg b) (hb : 0 < b)
    (U : J → Operator D) (h : ∀ j, IsString d (U j)) :
    Compiles (pair e d.toEmbedding) (select U)
      (denseCost b + n * denseCost (b+1)) := by
  choose V z hv hz he using h
  rw [show U = (fun j => z j • string d (V j)) from funext he,
    phase_table z (fun j => string d (V j))]
  exact ((dense e hb (diagonal_unit z hz)).left d.toEmbedding).mul (select_strings d e V hv)

end Qatlib.Papers.LindbladSim16.MainResults.Native
