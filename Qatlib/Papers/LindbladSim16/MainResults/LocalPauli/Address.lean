/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.TensorRegisters.RegisterModel.TensorLocality
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Pauli
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Local

@[expose] public section

/-!
# A fixed alphabet for operators on at most k sites
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {D n k m p q r : ℕ} {S : Finset (Fin n)} {A B : Operator D}
  {v : Fin D ≃ Reg n}

/-- Ordered wire addresses, each carrying a Pauli label, padded
to a common length. No bound on the number of local inputs is used. -/
abbrev Address (n k : ℕ) := Fin k → Option (Fin n × Fin 4)

theorem card (n k : ℕ) : Fintype.card (Address n k) = (n*4+1)^k := by
  simp only [Address,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_prod]

/-- Place the letters in the increasing order of the selected sites. -/
def encode (_hk : S.card ≤ k) (w : Fin S.card → Fin 4) : Address n k :=
  fun i => if h : i.val < S.card then some (wireEmbedding S ⟨i.val,h⟩,w ⟨i.val,h⟩) else none

private theorem present (hk : S.card ≤ k) (w : Fin S.card → Fin 4) (i : Fin S.card) :
    some (wireEmbedding S i,w i) ∈ Set.range (encode hk w) :=
  ⟨⟨i.val,i.isLt.trans_le hk⟩,by simp [encode,i.isLt]⟩

private theorem reported (hk : S.card ≤ k) (w : Fin S.card → Fin 4)
    (i : Fin n) (a : Fin 4) (h : some (i,a) ∈ Set.range (encode hk w)) :
    ∃ j : Fin S.card, wireEmbedding S j = i ∧ w j = a := by
  obtain ⟨j,hj⟩ := h
  rw [encode] at hj
  split at hj
  next hh =>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Option.some.inj hj)
    exact ⟨⟨j.val,hh⟩,h₁,h₂⟩
  · contradiction

/-- A static address selects a Pauli string. Unused addresses
can name the same string without affecting any expansion. -/
def letter (a : Address n k) (i : Fin n) : Fin 4 :=
  if h : ∃ j, some (i,j) ∈ Set.range a then h.choose else 0

theorem inside (hk : S.card ≤ k) (w : Fin S.card → Fin 4) (i : Fin S.card) :
    letter (encode hk w) (wireEmbedding S i) = w i := by
  have h : ∃ j, some (wireEmbedding S i,j) ∈ Set.range (encode hk w) :=
    ⟨w i,present hk w i⟩
  rw [letter,dite_eq_left h]
  obtain ⟨j,hj,he⟩ := reported _ _ _ _ h.choose_spec
  exact he.symm.trans (congrArg w ((wireEmbedding S).injective hj))

theorem away (hk : S.card ≤ k) (w : Fin S.card → Fin 4) {i : Fin n} (hi : i ∉ S) :
    letter (encode hk w) i = 0 := by
  rw [letter,dite_eq_right]
  rintro ⟨a,ha⟩
  obtain ⟨j,rfl,_⟩ := reported _ _ _ _ ha
  exact hi ((S.orderIsoOfFin rfl j).property)

theorem convention (i : Fin 4) : pauliBool i = Native.letter i := by
  fin_cases i <;> ext x y <;> cases x <;> cases y <;> rfl

end Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
