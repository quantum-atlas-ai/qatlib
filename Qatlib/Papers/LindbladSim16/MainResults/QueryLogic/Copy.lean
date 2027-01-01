/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Net

@[expose] public section

/-!
# Copying an address into distinct fresh wires
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryLogic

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

/-- The b consecutive physical positions starting at index a. -/
def block (h : a+b ≤ n) : Fin b ↪ Fin n where
  toFun j := ⟨a+j.val,by omega⟩
  inj' := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem block_index (h : a+b ≤ n) (j : Fin b) : (block h j).val = a+j.val := rfl

private theorem partial_copy (Q : Device Ω) {x : Ω × I → Reg b}
    (ha : 2 ≤ a) (hn : a+b ≤ n) (he : Clean e a) (hs : Shows e a (bits x))
    (k : ℕ) (hk : k ≤ b) :
    ∃ f, Moves Q e f (cellPrice*k) ∧ Keep e f a ∧ Clean f (a+k) ∧
      ∀ j : Fin b, j.val < k → ∀ ω i, f ω i (block hn j) = x (ω,i) j := by
  induction k with
  | zero =>
    rw [mul_zero,add_zero]
    exact ⟨e,Moves.self _ _,fun _ _ _ _ => rfl,he,fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨f,hf,h₀,h₁,h₂⟩ := ih (by omega)
    have h : Seen f (a+k) (fun u => x u ⟨k,hk⟩) :=
      (hs _ ⟨_,rfl⟩).keep h₀ (by omega)
    obtain ⟨u,hu,h₃,h₄,h₅⟩ := write Q (by omega) (by omega) h₁ h h (fun v _ => v)
    rw [Nat.mul_succ,←add_assoc]
    refine ⟨u,hf.trans hu,h₀.trans h₃ (by omega),h₄,fun j hj ω i => ?_⟩
    by_cases hje : j.val=k
    · have hj' : j = ⟨k,hk⟩ := Fin.ext hje
      subst j
      exact h₅ ω i
    · rw [h₃ _ (by rw [block_index]; omega)]
      exact h₂ j (by omega) ω i

/-- A line address may use a signal repeatedly. Copying the full
word into a new block makes the address map injective. -/
theorem copy (Q : Device Ω) {x : Ω × I → Reg b}
    (ha : 2 ≤ a) (hn : a+b ≤ n) (he : Clean e a) (hs : Shows e a (bits x)) :
    ∃ f, Moves Q e f (cellPrice*b) ∧ Keep e f a ∧ Clean f (a+b) ∧
      ∀ ω i j, f ω i (block hn j) = x (ω,i) j := by
  obtain ⟨f,hf,h₀,h₁,h₂⟩ := partial_copy Q ha hn he hs b le_rfl
  exact ⟨f,hf,h₀,h₁,fun ω i j => h₂ j j.isLt ω i⟩

end Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
