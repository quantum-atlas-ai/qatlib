/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Simulation
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureStinespring

@[expose] public section

/-!
# An exact cost contract for logical labels on qubit registers

Each witness is a legal list of single-qubit unitaries and CNOTs.
Labels may occupy only part of the physical basis. The matrix identity
excludes leakage from that code space.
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

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ↪ Reg n)

/-- The initialized columns for a finite computational basis code. -/
def pack : Matrix (Reg n) I ℂ := fun x i => if x = e i then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem pack_apply (x : Reg n) (i : I) :
    pack e x i = if x = e i then 1 else 0 := rfl

omit [DecidableEq I] in
theorem packed_row {J : Type} (V : Matrix I J ℂ) (i : I) (j : J) :
    (pack e * V) (e i) j = V i j := by
  classical
  simp [Matrix.mul_apply,pack,e.injective.eq_iff]

omit [Fintype I] in
theorem pack_iso : (pack e)ᴴ * pack e = 1 := by
  ext i j
  simp [Matrix.mul_apply,pack,Matrix.one_apply,e.injective.eq_iff,eq_comm]

omit [Fintype I] [DecidableEq I] in
theorem packed_column {J : Type} (V : Matrix J (Reg n) ℂ) (j : J) (i : I) :
    (V * pack e) j i = V j (e i) := by
  simp [Matrix.mul_apply,pack]

/-- A native circuit realizes the logical operator on the entire code
space. The output is required to remain in the same subspace. -/
def Compiles (U : Matrix I I ℂ) (g : ℕ) : Prop :=
  ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧ gs.length ≤ g ∧
    reflectionProgramMatrix gs * pack e = pack e * U

omit [DecidableEq I] in
theorem Compiles.increase {U : Matrix I I ℂ} {h : ℕ}
    (hc : Compiles e U g) (hg : g ≤ h) : Compiles e U h := by
  obtain ⟨gs,hl,hb,he⟩ := hc
  exact ⟨gs,hl,hb.trans hg,he⟩

omit [DecidableEq I] in
/-- Exact entries and native resource counts of the same word. -/
theorem Compiles.entries {U : Matrix I I ℂ} (hc : Compiles e U g) :
    ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) ≤ g ∧
      ∀ i j, reflectionProgramMatrix gs (e i) (e j) = U i j := by
  obtain ⟨gs,hl,hb,he⟩ := hc
  refine ⟨gs,hl,queryCount_reflectionCompile gs,(gateCount_reflectionCompile gs).trans_le hb,?_⟩
  intro i j
  rw [←packed_column e (reflectionProgramMatrix gs) (e i) j,he,packed_row]

end Qatlib.Papers.LindbladSim16.MainResults.Native
