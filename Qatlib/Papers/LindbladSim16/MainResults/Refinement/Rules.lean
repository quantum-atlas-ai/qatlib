/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Means

@[expose] public section

/-!
# Splitting one label into many physically distinct samples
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

/-- The first sample decodes to a purifier. With that sample fixed,
the next one decodes to an indicator. Both the conditional law and the
selected operation need only agree on the support of the preparations. -/
def Refines (G : J × A → Operator D) (B : J → Matrix A A ℂ) (P : Matrix J J ℂ)
    (j₀ : J) (z : A) (U : I × H → Operator D) (C : I → Matrix H H ℂ)
    (Q : Matrix I I ℂ) (i₀ : I) (w : H) :=
  ∃ (f : J → I) (g : J → A → H), Groups (prob P j₀) (prob Q i₀) f ∧
    ∀ j, prob P j₀ j ≠ 0 →
      Groups (prob (B j) z) (prob (C (f j)) w) (g j) ∧
      ∀ a, prob (B j) z a ≠ 0 → G (j,a) = U (f j,g j a)

variable (h : Refines G B P j₀ z U C Q i₀ w)

include h

omit [DecidableEq J] [DecidableEq A] in
theorem Refines.expected (F : Operator D → Operator D) (Y : Operator D → Operator D) :
    average (prob P j₀) (fun j =>
      Y (average (prob (B j) z) (fun a => F (G (j,a))))) =
    average (prob Q i₀) (fun i =>
      Y (average (prob (C i) w) (fun a => F (U (i,a))))) := by
  obtain ⟨f,g,hf,hg⟩ := h
  rw [←hf.average_eq]
  refine average_congr fun j hj => congrArg Y ?_
  rw [←(hg j hj).1.average_eq]
  exact average_congr fun a ha => congrArg F ((hg j hj).2 a ha)

theorem Refines.raw_eq (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ)
    (hC : ∀ i, C i ∈ Matrix.unitaryGroup _ ℂ) :
    raw (operation G B P) (j₀,z) = raw (operation U C Q) (i₀,w) := by
  apply LinearMap.ext
  intro X
  rw [raw_formula _ _ _ _ _ hB,raw_formula _ _ _ _ _ hC]
  exact h.expected (fun M => density M X) id

theorem Refines.accepted_eq :
    accepted (operation G B P) (j₀,z) (passed z) =
      accepted (operation U C Q) (i₀,w) (passed w) := by
  apply LinearMap.ext
  intro X
  rw [accepted_formula,accepted_formula]
  exact h.expected id (fun M => density M X)

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
