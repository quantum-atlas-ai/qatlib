/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Cell

@[expose] public section

/-!
# A shared register budget for reversible gates and oracle access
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

/-- A budget k accounts for at most k fresh wires and at most
cellPrice·k ordinary gates and complete XOR calls combined. The
witnessing program cannot depend on which instance is being run. -/
def Net (Q : Device Ω) (A B : Signals (Ω × I)) (k : ℕ) :=
  ∀ ⦃n a : ℕ⦄ ⦃e : Ω → I ↪ Reg n⦄, 2 ≤ a → a+k ≤ n → Clean e a → Shows e a A →
    ∃ f, Moves Q e f (cellPrice*k) ∧ Keep e f a ∧ Clean f (a+k) ∧ Shows f (a+k) B

namespace Net

theorem trans (h : Net Q A B k) (u : Net Q B C s) : Net Q A C (k+s) := by
  intro n a e ha hn he hs
  obtain ⟨d,hd,h₀,h₁,h₂⟩ := h ha (by omega) he hs
  obtain ⟨f,hf,h₃,h₄,h₅⟩ := u (by omega) (by omega) h₁ h₂
  rw [mul_add,←add_assoc]
  exact ⟨f,hd.trans hf,h₀.trans h₃ (by omega),h₄,h₅⟩

theorem frame (h : Net Q A B k) (D : Signals (Ω × I)) : Net Q (A ∪ D) (B ∪ D) k := by
  intro n a e ha hn he hs
  obtain ⟨f,hf,h₀,h₁,h₂⟩ := h ha hn he (fun _ hi => hs _ (.inl hi))
  refine ⟨f,hf,h₀,h₁,?_⟩
  rintro x (hx|hx)
  · exact h₂ x hx
  · exact (hs x (.inr hx)).keep h₀ (by omega)

theorem mono (h : Net Q A B k) (ht : k ≤ s) : Net Q A B s := by
  intro n a e ha hn he hs
  obtain ⟨f,hf,h₀,h₁,h₂⟩ := h ha (by omega) he hs
  exact ⟨f,hf.mono (Nat.mul_le_mul_left _ ht),h₀,fun ω => (h₁ ω).mono (by omega),
    fun _ h => (h₂ _ h).keep (fun _ _ _ _ => rfl) (by omega)⟩

/-- Every previously established Boolean computation is uniform even
when its signal type includes the unknown instance. -/
theorem known (Q : Device Ω) (h : Wires.Net A B k) : Net Q A B k := by
  induction h with
  | subset h =>
    intro n a e _ _ he hs
    rw [mul_zero,add_zero]
    exact ⟨e,Moves.self _ _,fun _ _ _ _ => rfl,he,fun x hx => hs x (h hx)⟩
  | cell hp hq F =>
    intro n a e ha hn he hs
    obtain ⟨f,hf,h₀,h₁,h₂⟩ := write Q ha hn he (hs _ hp) (hs _ hq) F
    rw [mul_one]
    refine ⟨f,hf,h₀,h₁,?_⟩
    rintro _ rfl
    exact ⟨⟨a,hn⟩,Nat.lt_succ_self _,h₂⟩
  | trans _ _ ih ku => exact ih.trans ku
  | frame _ D ih => exact ih.frame D
  | increase _ ht ih => exact ih.mono ht

end Net

end Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
