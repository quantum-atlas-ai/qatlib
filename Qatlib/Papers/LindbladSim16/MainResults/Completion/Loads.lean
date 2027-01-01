/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Program

@[expose] public section

/-!
# Binary preparation promises expressed solely as probabilities

The two gate lists are required to act on the explicit physical code.
Their measurement obligations involve one purifier frequency and the
conditional indicator frequencies. Legality implies unitarity.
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


theorem compiled_unitary [Fintype I] [DecidableEq I] {e : I ↪ Reg b}
    {M : Matrix I I ℂ} (hc : Compiles e M g) : M ∈ Matrix.unitaryGroup _ ℂ := by
  obtain ⟨gs,hl,_,he⟩ := hc
  have hu : (reflectionProgramMatrix gs)ᴴ * reflectionProgramMatrix gs = 1 :=
    (reflectionProgramMatrix_unitary _ hl).1
  have hh := congrArg (fun V : Matrix (Reg b) I ℂ => Vᴴ * V) he.symm
  change (Native.pack e * M)ᴴ * (Native.pack e * M) =
    (reflectionProgramMatrix gs * Native.pack e)ᴴ *
      (reflectionProgramMatrix gs * Native.pack e) at hh
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (Native.pack e)ᴴ,
    Native.pack_iso,Matrix.one_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc (reflectionProgramMatrix gs)ᴴ,hu,Matrix.one_mul,Native.pack_iso] at hh
  exact Matrix.mem_unitaryGroup_iff'.mpr hh

/-- Specify only the two input probability laws and the actual prices
of the coherent physical words. -/
def Loads (R : Rows D J A) (j₀ : J) (z : A) (e : J × A ↪ Reg b) (u v : ℕ) :=
  ∃ B P : Matrix (J × A) (J × A) ℂ, Compiles e B u ∧ Compiles e P v ∧
    (∀ j x, ‖B x (j,z)‖^2 = indicatorProb R z j x) ∧
    (∀ x, ‖P x (j₀,z)‖^2 = purifierProb R z x)

theorem loads_iff {e : J × A ↪ Reg b} :
    Loads R j₀ z e u v ↔
    ∃ B P : Matrix (J × A) (J × A) ℂ,
      Compiles e B u ∧ Compiles e P v ∧ Matches R j₀ z B P := by
  constructor
  · rintro ⟨B,P,hb,hp,h⟩
    exact ⟨B,P,hb,hp,matches_iff.mpr ⟨compiled_unitary hb,compiled_unitary hp,h⟩⟩
  · rintro ⟨B,P,hb,hp,h⟩
    exact ⟨B,P,hb,hp,(matches_iff.mp h).2.2⟩

theorem original {e : J × A ↪ Reg b} (hb : Compiles e (referenceB R z) u)
    (hp : Compiles e (referenceP R j₀) v) : Loads R j₀ z e u v :=
  ⟨_,_,hb,hp,indicator_probability R z,purifier_probability R j₀ z⟩

/-- The supplied program can be used without modifying its auxiliary
columns or making a canonical choice of angle phases. -/
theorem loads_power (d : Fin D ≃ Reg n) {e : J × A ↪ Reg b}
    (he : Tagged e j₀ z) (hl : Loads R j₀ z e u v)
    (hc : Compiles (pair e d.toEmbedding) (select (table R)) g)
    (hp : 0 < R.weight) (hs : R.weight^1 ≤ 4) (k : ℕ) :
    Realized d (k*(b+1)) ((simulated R j₀ z hp hs).map^k)
      (k*(b+1)+k*Native.fullCost (2*u+v+g) 1) := by
  obtain ⟨B,P,hb,hp',hm⟩ := loads_iff.mp hl
  exact compiled_power d he hm (compiled_row hm hb hp' hc) hp hs k

end Qatlib.Papers.LindbladSim16.MainResults.Completion
