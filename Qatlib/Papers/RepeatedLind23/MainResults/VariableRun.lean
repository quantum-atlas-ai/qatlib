/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.VariableCircuit

@[expose] public section

/-!
# Repeating an ordered pass with fresh work registers

Each location receives a separate register even when its label has
already occurred in an earlier pass. The total dimension multiplies the
local dimensions once per occurrence.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.VariableBath

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Deferred (order repeat_run)

variable {D m : ℕ} {A : Fin m → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Ordered register types over all passes. -/
abbrev locations (A : Fin m → Type) (n : ℕ) (j : Fin (order m n).length) :=
  A ((order m n).get j)

/-- The full circuit with exactly the given local gates at every occurrence. -/
def program (A : Fin m → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (U : Gates D A) (n : ℕ) :=
  circuit (locations A n) (fun j => U ((order m n).get j))

/-- Supply all local inputs independently, in chronological order. -/
def supply (A : Fin m → Type) (B : Supply A) (n : ℕ) :=
  fresh (A := locations A n) (fun j => B ((order m n).get j))

omit [∀ i, DecidableEq (A i)] in
/-- The product of local dimensions is raised to the number of passes. -/
theorem register_count (n : ℕ) :
    Fintype.card (Bank (locations A n)) = (∏ i, Fintype.card (A i)) ^ n := by
  rw [Fintype.card_pi]
  let f : Fin m → ℕ := fun i => Fintype.card (A i)
  change (∏ j, (f ∘ (order m n).get) j) = (∏ i, f i) ^ n
  rw [← List.prod_ofFn, ← List.map_ofFn, List.ofFn_get]
  induction n with
  | zero => simp [order]
  | succ n ih =>
    unfold order at *
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append,
      List.map_ofFn, List.prod_ofFn, ih, pow_succ']
    rfl

/-- All pulses are applied unitarily before a single joint discard. The system output
is exactly the repeated reduced map on the same inputs. -/
theorem exact_program (U : Gates D A) (B : Supply A)
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup _ ℂ)
    (hb : ∀ i, (B i).PosSemidef ∧ (B i).trace = 1) (n : ℕ) :
    let W := program A U n
    let Y := supply A B n
    W ∈ Matrix.unitaryGroup _ ℂ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧
    ∀ X, (W * (X ⊗ₖ Y) * Wᴴ).traceRight =
      (Collision.run (fun i => step (U i) (B i)))^[n] X := by
  intro W Y
  obtain ⟨hh,ht⟩ := fresh_density (A := locations A n) (fun j => B ((order m n).get j))
    (fun j => hb ((order m n).get j))
  refine ⟨circuit_unitary (A := locations A n) _ (fun j => hu ((order m n).get j)),hh,ht,?_⟩
  intro X
  unfold W Y program supply
  rw [reduced]
  exact repeat_run (fun i => step (U i) (B i)) n X

end Qatlib.Papers.RepeatedLind23.MainResults.VariableBath
