/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.NamedGates.Program
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Concat

@[expose] public section

/-!
# Preserving physical endpoints and final work-register discard
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.NamedGates

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
  {n b N : ℕ}

/-- A concrete assignment of every physical register bit to a
named data or work wire. -/
def labels (f : Fin n ≃ W) (b : ℕ) : Fin (b+n) ≃ W ⊕ Fin b :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumComm (Fin b) (Fin n)).trans (Equiv.sumCongr f (Equiv.refl _)))

variable (f : Fin n ≃ W) (d : Fin (dim W) ≃ Reg n)
  (hd : ∀ i j, d i j = decide (f j ∈ (basis W).symm i))

include hd

theorem layout (b : ℕ) : Covers (labels f b) (Native.layout d b) := by
  intro x j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have he : labels f b (i.castAdd n) = Sum.inr i := by
      have hs : (finSumFinEquiv : Fin b ⊕ Fin n ≃ Fin (b+n)).symm (i.castAdd n) =
          Sum.inl i := by rw [Equiv.symm_apply_eq]; rfl
      simp only [labels,Equiv.trans_apply,hs]
      rfl
    rw [he]
    exact (Native.prefix_read x.1 (d x.2) i).symm
  · have he : labels f b (Fin.natAdd b i) = Sum.inl (f i) := by
      have hs : (finSumFinEquiv : Fin b ⊕ Fin n ≃ Fin (b+n)).symm (Fin.natAdd b i) =
          Sum.inr i := by rw [Equiv.symm_apply_eq]; rfl
      simp only [labels,Equiv.trans_apply,hs]
      rfl
    rw [he]
    exact ((Native.suffix_read x.1 (d x.2) i).trans (hd _ i)).symm

/-- Every compiled channel in the chosen bit order is a circuit in
the lower-bound model. The gate count, clean ancillas and retained
data endpoints agree exactly. -/
theorem transfer {T : Module.End ℂ (Operator (dim W))} {g : ℕ}
    (hn : 2 ≤ b+n) (hc : Native.Realized d b T g) :
    ∃ k ≤ g, ∃ u : Program W (Fin b) k, (realize u).map = T := by
  obtain ⟨gs,hl,_,hg,he⟩ := hc
  rw [gateCount_reflectionCompile] at hg
  obtain ⟨u,hu⟩ := conversion (layout f d hd b) hn gs hl
  have hu' : clean u = Native.output d b gs := by
    ext x j
    rw [clean_entry]
    exact hu x (blank (Fin b),j)
  refine ⟨_,hg,u,?_⟩
  change Circuit.discard (clean u) = T
  rw [hu',he]

end Qatlib.Papers.LindbladSim16.MainResults.NamedGates
