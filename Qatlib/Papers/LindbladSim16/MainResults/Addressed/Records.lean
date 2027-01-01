/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Order

@[expose] public section

/-!
# One phase bit per occupied record handles every compressed coefficient

A zero compressed coefficient retains the unphased word. A zero-mass
row is bypassed completely. These are different branches and both are
verified on the full code space, including invalid row-word pairs.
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

/-- An address in the two compressed control registers. -/
abbrev LabelPair (z : J × A) (r h : ℕ) :=
  Small z.1 r h × Small z r h

/-- The actual small table, including the single phase-enable bit. -/
def access (x : Bool × J × A) : Operator D :=
  if x.1 then phaseAbsorbed (R.coeff x.2.1) (R.gate x.2.1) x.2.2
  else R.gate x.2.1 x.2.2

/-- Every real or padded record under the coherent control of a row. -/
def records (x : LabelPair z r h) (i : Fin h) : Bool × J × A :=
  let C := Truncation.compressed R z r h
  if 0 < C.mass x.1 then (decide (C.coeff x.1 x.2 ≠ 0),lookup x.2 i.rev)
  else (false,z)

omit [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] in
theorem access_string (d : Fin D ≃ Reg n) (hp : ∀ j a, IsString d (R.gate j a))
    (x : Bool × J × A) : IsString d (access R x) := by
  rw [access]
  split
  · exact (hp _ _).phase _
  · exact hp _ _

omit [Fintype J] [Fintype A] in
theorem nonzero_component (x : LabelPair z r h)
    (hx : (Truncation.compressed R z r h).coeff x.1 x.2 ≠ 0) :
    (Truncation.compressed R z r h).coeff x.1 x.2 = Truncation.scalar R x.2.val := by
  change Truncation.component R x.1.val x.2.val = _
  change Truncation.component R x.1.val x.2.val ≠ 0 at hx
  rw [Truncation.component] at hx ⊢
  split <;> simp_all

theorem word_map (U : I → Operator D) (f : K → I) (x : Fin h → K) :
    word U (fun i => f (x i)) = word (fun j => U (f j)) x := by
  induction h with
  | zero => rfl
  | succ h ih => rw [word,word,ih]

theorem idle_word (U : I → Operator D) {z : I} (hz : U z = 1) (h : ℕ) :
    word U (fun _ : Fin h => z) = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [word,ih,hz,Matrix.one_mul]

/-- Exact identity of the selected logical gates with all coefficient
phases, including cases that receive no initial amplitude. -/
theorem records_eq (hc : R.coeff z.1 z.2 = 1) (hg : R.gate z.1 z.2 = 1)
    (x : LabelPair z r h) :
    word (access R) (records R z x) =
      branchGate (Truncation.compressed R z r h) x.1 x.2 := by
  let C := Truncation.compressed R z r h
  by_cases hr : 0 < C.mass x.1
  · have hb : records R z x = (fun i =>
        (decide (C.coeff x.1 x.2 ≠ 0),lookup x.2 i.rev)) := by
      funext i
      exact ite_eq_left hr
    by_cases hx : C.coeff x.1 x.2 ≠ 0
    · have he := nonzero_component R z x hx
      have hn : Truncation.scalar R x.2.val ≠ 0 := fun h => hx (he.trans h)
      let U := fun p : J × A => coefficientPhase (R.coeff p.1 p.2) • R.gate p.1 p.2
      have hu : U z = 1 := by simp [U,hc,hg,coefficientPhase]
      have hf : word (access R) (records R z x) = word U (fun i => lookup x.2 i.rev) := by
        rw [hb,decide_eq_true hx]
        exact word_map (access R) (fun p => (true,p)) (fun i => lookup x.2 i.rev)
      rw [hf,occupied U hu,branchGate,ite_eq_left hr,phaseAbsorbed,he]
      exact phase_word _ _ _ hn
    · have he : C.coeff x.1 x.2 = 0 := not_ne_iff.mp hx
      let U := fun p : J × A => R.gate p.1 p.2
      have hf : word (access R) (records R z x) = word U (fun i => lookup x.2 i.rev) := by
        rw [hb,decide_eq_false hx]
        exact word_map (access R) (fun p => (false,p)) (fun i => lookup x.2 i.rev)
      rw [hf,occupied U hg,branchGate,ite_eq_left hr,phaseAbsorbed,he,coefficientPhase_zero,one_smul]
      rfl
  · rw [branchGate,ite_eq_right hr]
    have he : records R z x = (fun _ => (false,z)) := by
      funext i
      exact ite_eq_right hr
    rw [he]
    exact idle_word (access R) (z:=(false,z)) hg h

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
