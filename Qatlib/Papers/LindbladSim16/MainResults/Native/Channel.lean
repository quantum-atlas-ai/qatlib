/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Extension

@[expose] public section

/-!
# Channel semantics of an elementary gate list

The data basis is fixed in advance. Every auxiliary bit starts at zero
and every auxiliary bit is discarded. The circuit is independent of the
unknown input operator.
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

variable (d : Fin D ≃ Reg n)

/-- Place the work bits before the data bits, without modifying the data
basis convention. -/
def layout (b : ℕ) : Reg b × Fin D ≃ Reg (b+n) :=
  (Equiv.prodCongr (Equiv.refl _) d).trans (regAppendEquiv b n).symm

/-- Actual physical output columns of the initialized circuit. -/
def output (b : ℕ) (gs : List (ReflectionGate (b+n))) :
    Matrix (Reg b × Fin D) (Fin D) ℂ :=
  fun x j => reflectionProgramMatrix gs (layout d b x) (layout d b (fun _ => false,j))

/-- Channel cost measured in the same word that acts on the initialized
joint register. -/
def Realized (b : ℕ) (T : Module.End ℂ (Operator D)) (g : ℕ) : Prop :=
  ∃ gs : List (ReflectionGate (b+n)), reflectionLegal gs ∧
    QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) ≤ g ∧
    discard (output d b gs) = T

theorem Realized.increase {T : Module.End ℂ (Operator D)} {h : ℕ}
    (hc : Realized d b T g) (hg : g ≤ h) : Realized d b T h := by
  obtain ⟨gs,hl,hq,hb,he⟩ := hc
  exact ⟨gs,hl,hq,hb.trans hg,he⟩

/-- Compile the given dilation on the exact work register. -/
theorem realize_columns (hn : 0 < b+n) {V : Matrix (Reg b × Fin D) (Fin D) ℂ}
    (hv : Vᴴ * V = 1) :
    Realized d b (discard V) (denseCost (b+n)) := by
  let f : Fin D → Reg b × Fin D := fun j => (fun _ => false,j)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  obtain ⟨M,ha,hb,he⟩ := exists_unitary_extend_cols _ f hi hv
  have hu : M ∈ Matrix.unitaryGroup _ ℂ := ⟨ha,hb⟩
  obtain ⟨gs,hl,hq,hg,hr⟩ := Compiles.entries _ (dense (layout d b).toEmbedding hn hu)
  have hm : output d b gs = V := by
    ext x j
    exact (hr x (f j)).trans (he x j)
  exact ⟨gs,hl,hq,hg,by rw [hm]⟩

end Qatlib.Papers.LindbladSim16.MainResults.Native
