/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.RoutedLayer

@[expose] public section

/-!
# Coherent selection at the maximum branch length

The recursive search in [HoyerMoscaDeWolf2003, p. 8] may call
different child algorithms in superposition. We multiplex the entire
sequence of padded layers, including the intervening fixed gates.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {L R S T : Type} [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- Select a routed layer on the second register by the first register. -/
def Layer.select (B : S → Layer L R) : Layer L (S × R) where
  addr z := (B z.1).addr z.2
  flip z := (z.1, (B z.1).flip z.2)
  inv z := Prod.ext rfl ((B z.1).inv z.2)
  stable z := (B z.1).stable z.2

omit [Fintype R] [Fintype S] in
/-- Multiplexed conditional permutations form a single routed layer. -/
theorem Layer.select_gate (B : S → Layer L R) (x : L → Bool) :
    (select B).gate x = controlledBlock fun i => (B i).gate x := by
  ext ⟨i,r⟩ ⟨j,s⟩
  by_cases h : i = j
  · subst j
    cases hb : x ((B i).addr s) <;> simp [controlledBlock, gate, permMatrix, act, select, hb]
  cases hb : x ((B j).addr s) <;> simp [controlledBlock, gate, permMatrix, act, select, hb, h]

namespace Routes

/-- The cost of coherent control is a common layer count, independent
of the number of control addresses. -/
theorem select {q : ℕ} (U : S → (L → Bool) → Gate R)
    (h : ∀ i, Routes q (U i)) :
    Routes q (fun x => controlledBlock (fun i => U i x)) := by
  induction q generalizing U with
  | zero =>
    change ∀ i, ∃ A : Gate R, A ∈ unitaryGroup R ℂ ∧ ∀ x, U i x = A at h
    choose A ha he using h
    exact ⟨controlledBlock A, select_unitary A ha, fun x => by simp only [he]⟩
  | succ n ih =>
    change ∀ i, ∃ (A : Gate R) (B : Layer L R) (D : (L → Bool) → Gate R),
      A ∈ unitaryGroup R ℂ ∧ Routes n D ∧ ∀ x, U i x = A * B.gate x * D x at h
    choose A B D ha hd he using h
    refine ⟨controlledBlock A, Layer.select B, fun x => controlledBlock fun i => D i x,
      select_unitary A ha, ih D hd, fun x => ?_⟩
    simp only [he, select_mul, Layer.select_gate]

/-- A circuit can act on the second factor of a product while leaving the
first factor unchanged, with no additional input layers. -/
theorem onRight (S : Type) [Fintype S] [DecidableEq S]
    {q : ℕ} {U : (L → Bool) → Gate R} (h : Routes q U) :
    Routes q (fun x => TensorGate (1 : Gate S) (U x)) := by
  have he : (fun x => TensorGate (1 : Gate S) (U x)) =
      fun x => controlledBlock (fun _ : S => U x) := by
    funext x
    ext ⟨i,r⟩ ⟨j,s⟩
    simp [tensorGate_apply, Matrix.one_apply, controlledBlock, ite_mul]
  rw [he]
  exact select _ fun _ => h

end Routes

end Qatlib.Papers.BndErrSearch03.MainResults.Search
