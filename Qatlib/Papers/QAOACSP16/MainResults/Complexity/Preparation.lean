/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Hadamard

@[expose] public section

/-!
# Create the normalized uniform state from the all-zero input

After applying the rotations on a set S, amplitudes vanish on
strings having a one outside S. This yields a direct induction
on the preparation word.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Computational basis input with every bit zero. -/
def zero (V : Type) [Fintype V] [DecidableEq V] (x : V → Bool) : ℂ :=
  if x = fun _ => false then 1 else 0

/-- A uniform state on S with zeros on all untouched wires. -/
def partialState (S : Finset V) (x : V → Bool) : ℂ :=
  if ∀ i ∉ S, x i = false then (Real.sqrt 2 : ℂ)⁻¹ ^ S.card else 0

/-- One more wire joins the prepared set. -/
theorem prepare_insert {v : V} {S : Finset V} (hv : v ∉ S) :
    hadamard v *ᵥ partialState S = partialState (insert v S) := by
  funext x
  rw [hadamard_apply]
  by_cases h : ∀ i ∉ insert v S, x i = false
  · have h₁ : (∀ i ∉ S, x i = false) ↔ x v = false := by
      refine ⟨fun he => he v hv,?_⟩
      intro he i hi
      by_cases e : i = v
      · exact e ▸ he
      · exact h i (by simp [e,hi])
    have h₂ : (∀ i ∉ S, toggle v x i = false) ↔ x v = true := by
      constructor
      · intro he
        simpa [toggle] using he v hv
      · intro hx i hi
        by_cases e : i = v
        · simp [toggle,e,hx]
        · simp [toggle,e,h i (by simp [e,hi])]
    rw [partialState,partialState,partialState,ite_eq_left h,
      Finset.card_insert_of_notMem hv,pow_succ']
    simp only [h₁,h₂]
    cases x v <;> simp [Hyper.spin]
  · have hx : ¬∀ i ∉ S, x i = false := fun hx =>
      h fun i hi => hx i (fun hm => hi (Finset.mem_insert_of_mem hm))
    have hy : ¬∀ i ∉ S, toggle v x i = false := by
      intro he
      apply h
      intro i hi
      obtain ⟨hne,hs⟩ := by simpa [not_or] using hi
      simpa [toggle,hne] using he i hs
    simp only [partialState,ite_eq_right hx,ite_eq_right hy,ite_eq_right h,mul_zero,add_zero]

/-- Apply the gates in reverse enumeration order. -/
def prepare : List V → List (Step (V → Bool))
  | [] => []
  | v::vs => prepare vs ++ [.gate (hadamard v)]

/-- The preparation word actually acts on the zero register and
uses one one-site gate per enumerated qubit. -/
theorem prepare_spec (vs : List V) (hn : vs.Nodup) :
    ∃ M, Implements vs.toFinset (prepare vs) M vs.length ∧
      M *ᵥ zero V = partialState vs.toFinset := by
  induction vs with
  | nil =>
    refine ⟨1,Implements.empty _,?_⟩
    rw [Matrix.one_mulVec,List.toFinset_nil]
    funext x
    simp [zero,partialState,funext_iff]
  | cons v vs ih =>
    obtain ⟨hv,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨M,hM,he⟩ := ih hn
    rw [List.toFinset_cons]
    have hh : Implements (insert v vs.toFinset) [.gate (hadamard v)] (hadamard v) 1 :=
      Implements.single (hadamard_unitary v)
        ⟨{v},by simp,by simp,hadamard_local v⟩
    refine ⟨_,(hM.widen (Finset.subset_insert _ _)).append hh,?_⟩
    rw [← Matrix.mulVec_mulVec,he,prepare_insert (by simpa using hv)]

/-- A preparation from |0…0⟩ using exactly n gates. -/
theorem prepare_all (V : Type) [Fintype V] [DecidableEq V] :
    ∃ M, Implements Finset.univ (prepare Finset.univ.toList) M (Fintype.card V) ∧
      M *ᵥ zero V = plus V := by
  obtain ⟨M,hM,he⟩ := prepare_spec (Finset.univ : Finset V).toList Finset.univ.nodup_toList
  rw [Finset.toList_toFinset,Finset.length_toList,Finset.card_univ] at hM
  refine ⟨M,hM,he.trans ?_⟩
  funext x
  simp [partialState,plus]

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates
