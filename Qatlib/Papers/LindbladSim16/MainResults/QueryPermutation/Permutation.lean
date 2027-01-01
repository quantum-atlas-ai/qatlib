/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation.Cleanup
public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Tensor

@[expose] public section

/-!
# From a classical involution to a clean uniform quantum permutation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (prefixBits suffix prefix_read suffix_read prefix_place suffix_place)

variable {d : I ↪ Reg n} {σ : Ω → I → I}

def code (d : I ↪ Reg n) (k : ℕ) :=
  (Wires.pad d k).trans (prefixBits (2+n+k) (fun _ : Fin (2+n+k) => false))

theorem padded (h : Net Q (source Ω d) (bits (fun z => d (σ z.1 z.2))) k) :
    Net Q (source Ω d) (bits (fun z => Wires.pad d k (σ z.1 z.2))) k := by
  apply h.keep.right
  rintro _ ⟨i,rfl⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun u => ?_) (fun u => ?_) j
    · left; right
      refine ⟨![false,true] u,funext fun z => ?_⟩
      exact ((prefix_read _ (fun _ : Fin k => false) (u.castAdd n)).trans
        (prefix_read ![false,true] (d (σ z.1 z.2)) u)).symm
    · right
      refine ⟨u,funext fun z => ?_⟩
      exact ((prefix_read _ (fun _ : Fin k => false) (Fin.natAdd 2 u)).trans
        (suffix_read ![false,true] (d (σ z.1 z.2)) u)).symm
  · left; right
    refine ⟨false,funext fun z => ?_⟩
    exact (suffix_read _ (fun _ : Fin k => false) j).symm

variable [Fintype I] [DecidableEq I]

theorem action (h : Moves Q e f g) (hf : ∀ ω i, f ω i = e ω (σ ω i)) :
    Compiled Q e (fun ω => permMatrix (σ ω)) g := by
  obtain ⟨l,hl,hg,ha⟩ := h
  refine ⟨l,hl,hg,fun ω => ?_⟩
  rw [ha]
  ext y x
  simp [Matrix.mul_apply,pack,permMatrix,hf]

/-- Both scratch registers are restored and the logical data
stay at the original wire addresses. -/
theorem permutation (hs : ∀ ω, Function.Involutive (σ ω))
    (h : Net Q (source Ω d) (bits (fun z => d (σ z.1 z.2))) k) :
    Compiled Q (fun _ => code d k) (fun ω => permMatrix (σ ω))
      (4*(cellPrice*k)+4*(2+n+k)) := by
  let E := fun _ : Ω => Wires.pad d k
  let F := fun ω => (hs ω).toPerm.toEmbedding.trans (E ω)
  have ht : Moves Q (park E) (joined E F) (2*(cellPrice*k)+(2+n+k)) := emit (padded h)
  have hu := clean_involution ht hs (fun _ _ => rfl)
  have hp := action (σ:=σ) hu (fun _ _ => rfl)
  exact hp.mono (by omega)

/-- The sign is applied on the output row, after the permutation. -/
theorem signed (hs : ∀ ω, Function.Involutive (σ ω))
    (h : Net Q (source Ω d) (bits (fun z => d (σ z.1 z.2))) k)
    (hp : Net Q (source Ω d) {p} k) :
    Compiled Q (fun _ => code d k)
      (fun ω => Native.mark (fun i => p (ω,i)) * permMatrix (σ ω))
      (6*(cellPrice*k)+4*(2+n+k)+1) := by
  have hz := hp.phase.routed
    (P:=fun _ => prefixBits (2+n+k) (fun _ : Fin (2+n+k) => false))
    (fun _ => prefix_place _ _)
  exact (hz.mul (permutation hs h)).mono (by omega)

end Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation
