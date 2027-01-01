/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Target

@[expose] public section

/-!
# Chronological selection needs no weight-dependent phase flag
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Rejection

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


open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob)
open scoped Classical

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {h a c : ℕ} {U : Matrix I I ℂ} {V : Matrix J J ℂ}

open Qatlib.Papers.LindbladSim16.MainResults.Draw (Budget coin total categorical slot trial Trial)

variable {W : Matrix (Fin r) (Fin r) ℂ} {o : Fin r} {z : I}
  {w : I → ℝ} {F : ℕ → ℝ} {M : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Draw
  (pass output jumpTable jumpPrior jumpTrial keep)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional
  (Jump Marked Record Selects purifier good proposal coefficients marks driftTable driftPrior driftTrial)
open Qatlib.Papers.LindbladSim16.MainResults.Mass
  (normalization background freeMass activeMass)

variable (L : Lists D m q) {t : ℝ}
set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup bypass compressed)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional (path)

/-- One original joint term with its scalar phase. -/
def term (t : ℝ) (x : Option (Fin m) × Label m q) :=
  phaseAbsorbed ((L.rows t).coeff x.1) ((L.rows t).gate x.1) x.2

theorem term_unitary (t : ℝ) (x : Option (Fin m) × Label m q) :
    term L t x ∈ Matrix.unitaryGroup _ ℂ :=
  phaseAbsorbed_unitary _ _ ((L.rows t).unitary x.1) _

theorem term_blank (t : ℝ) : term L t (bypass m q) = 1 := by
  rw [term,phaseAbsorbed,Truncation.identity_branch]
  simp [coefficientPhase]
  rfl

/-- The product has h gates, with the blank representing identity. -/
def chronological (t : ℝ) (x : Record m q r h) :=
  word (term L t) (fun i => lookup (path x) i.rev)

theorem chronological_unitary (t : ℝ) (x : Record m q r h) :
    chronological L t x ∈ Matrix.unitaryGroup _ ℂ := by
  suffices ∀ y : Fin h → Option (Fin m) × Label m q,
      word (term L t) y ∈ Matrix.unitaryGroup _ ℂ from this _
  clear x
  induction h with
  | zero => exact fun _ => one_mem _
  | succ h ih => exact fun y => mul_mem (ih (fun i => y i.succ)) (term_unitary L t (y 0))

theorem selects (t : ℝ) :
    Selects (r:=r) (h:=h) L t (chronological L t) := by
  intro p x _ _ hm hc
  let C := compressed (L.rows t) (bypass m q) r h
  let z := bypass m q
  let a := path (p,x)
  let j := purifier p
  have he : C.coeff j a = Truncation.scalar (L.rows t) a.val :=
    nonzero_component (L.rows t) z (j,a) hc
  have hn : Truncation.scalar (L.rows t) a.val ≠ 0 := fun h => hc (he.trans h)
  change word (term L t) (fun i => lookup a i.rev) = Native.branchGate C j a
  erw [occupied _ (term_blank L t),Native.branchGate,ite_eq_left hm,phaseAbsorbed,he]
  exact phase_word (fun y : Option (Fin m) × Label m q => (L.rows t).gate y.1 y.2)
    (fun y : Option (Fin m) × Label m q => (L.rows t).coeff y.1 y.2) a.val hn

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
