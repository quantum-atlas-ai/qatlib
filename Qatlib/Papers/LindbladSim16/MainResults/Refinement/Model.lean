/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Rules

@[expose] public section

/-!
# Replacing the original control alphabet in a row circuit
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

/-- Measurement laws expressed with the original row coefficients.
A physical sample can contain a permutation, padding, or other records. -/
def Models (G : J × A → Operator D) (B : J → Matrix A A ℂ) (P : Matrix J J ℂ)
    (j₀ : J) (z : A) (R : Rows D I H) (i₀ : I) (w : H) :=
  Refines G B P j₀ z (table R) (Native.prep R w) (nonnegativePrepare R.mu i₀) i₀ w

omit [DecidableEq J] [DecidableEq A] in
theorem models_iff :
    Models G B P j₀ z R i₀ w ↔
      ∃ (f : J → I) (g : J → A → H),
        Groups (prob P j₀) (fun i => R.mass i ^ 2 / R.weight) f ∧
        ∀ j, prob P j₀ j ≠ 0 →
          Groups (prob (B j) z) (fun a => indicatorProb R w (f j) (f j,a)) (g j) ∧
          ∀ a, prob (B j) z a ≠ 0 → G (j,a) = table R (f j,g j a) := by
  have he : prob (nonnegativePrepare R.mu i₀) i₀ = fun i => R.mass i ^ 2 / R.weight := by
    funext i
    rw [prob,nonnegativePrepare_column _ _ R.mu_nonneg,Complex.norm_of_nonneg (R.mu_nonneg _),
      Rows.mu,div_pow,R.root_sq]
  have hb (i : I) : prob (Native.prep R w i) w = fun a => indicatorProb R w i (i,a) := by
    funext a
    rw [←indicator_probability R w i (i,a)]
    simp only [prob,referenceB,select,Matrix.of_apply,ite_true]
  simp only [Models,Refines,he,hb]

variable (h : Models G B P j₀ z R i₀ w)

include h

theorem Models.raw_eq (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ) :
    raw (operation G B P) (j₀,z) = raw (R.circuit i₀ w) (i₀,w) := by
  rw [canonical]
  exact Refines.raw_eq h hB (Native.prep_unitary R w)

theorem Models.accepted_eq :
    accepted (operation G B P) (j₀,z) (passed z) =
      accepted (R.circuit i₀ w) (i₀,w) (passed w) := by
  rw [canonical]
  exact Refines.accepted_eq h

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
