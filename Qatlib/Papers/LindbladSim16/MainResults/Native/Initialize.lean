/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Channel
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Relabel

@[expose] public section

/-!
# Initialization of any chosen work label from zero with ordinary X gates

The cost is at most the number of work bits. Data wires are left
untouched on the full computational basis.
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

/-- Flip precisely the listed bits of a computational basis state. -/
def toggle (s : Finset (Fin N)) (x : Reg N) : Reg N :=
  fun j => if j ∈ s then !x j else x j

theorem toggle_insert (s : Finset (Fin N)) (x : Reg N) (i : Fin N) (hi : i ∉ s) :
    toggle (insert i s) x = Function.update (toggle s x) i (!(toggle s x i)) := by
  funext j
  by_cases h : j=i
  · subst j; simp [toggle,hi]
  · rw [Function.update_of_ne h]
    simp [toggle,h]

theorem toggle_word (s : Finset (Fin N)) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧ gs.length = s.card ∧
      ∀ x : Reg N, reflectionProgramMatrix gs *ᵥ Ket x = Ket (toggle s x) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp [reflectionLegal],rfl,?_⟩
    intro x
    rw [reflectionProgramMatrix,Matrix.one_mulVec]
    rfl
  | @insert i s hi ih =>
    obtain ⟨gs,hl,hg,he⟩ := ih
    let a : ReflectionGate N := .inl (i,PauliX)
    have ha : reflectionGateLegal a := pauliX_unitary
    refine ⟨gs++[a],(reflectionLegal_append _ _).mpr ⟨hl,by simpa [reflectionLegal] using ha⟩,
      by simp [hg,hi],?_⟩
    intro x
    rw [reflectionProgramMatrix_append,reflectionProgramMatrix,reflectionProgramMatrix,
      Matrix.one_mul,←Matrix.mulVec_mulVec,he,toggle_insert s x i hi]
    change ApplyGate (wireGate N i PauliX) _ = _
    rw [applyGate_wireGate_ket]
    cases h : toggle s x i <;> simp [PauliX,permMatrix]

variable (d : Fin D ≃ Reg n)

theorem initial_word (z : Reg b) :
    ∃ gs : List (ReflectionGate (b+n)), reflectionLegal gs ∧ gs.length ≤ b ∧
      ∀ i, reflectionProgramMatrix gs *ᵥ Ket (layout d b (fun _ => false,i)) =
        Ket (layout d b (z,i)) := by
  let s := Finset.univ.filter (fun i => z i)
  obtain ⟨gs,hl,hg,he⟩ := toggle_word (s.image (Fin.castAdd n))
  refine ⟨gs,hl,?_,?_⟩
  · rw [hg]
    exact Finset.card_image_le.trans (by simpa using Finset.card_le_univ s)
  · intro i
    rw [he]
    congr 1
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · change toggle _ ((regAppendEquiv b n).symm (fun _ => false,d i)) (j.castAdd n) =
        (regAppendEquiv b n).symm (z,d i) (j.castAdd n)
      rw [toggle,prefix_read,prefix_read]
      simp [s]
    · change toggle _ ((regAppendEquiv b n).symm (fun _ => false,d i)) (Fin.natAdd b j) =
        (regAppendEquiv b n).symm (z,d i) (Fin.natAdd b j)
      have hh : Fin.natAdd b j ∉ s.image (Fin.castAdd n) := by
        intro h
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
        simp [Fin.ext_iff] at ha
        omega
      rw [toggle,suffix_read,suffix_read,ite_eq_right hh]

end Qatlib.Papers.LindbladSim16.MainResults.Native
