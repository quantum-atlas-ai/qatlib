/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Bit

@[expose] public section

/-!
# Finite conjunctions and equality checks in the binary compiler
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Boolean

open scoped Classical
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits source Net Signals)

variable {I J X : Type} {n k b a c d : ℕ}
variable {A B : Signals I} {p q : I → Bool}

theorem every [Fintype J] (hc : Constants A) (f : I → J → Bool)
    (hf : ∀ j, Has A (fun i => f i j) k) :
    Has A (fun i => decide (∀ j, f i j = true)) (Fintype.card J * (k+1)) := by
  classical
  suffices h : ∀ s : Finset J, Has A (fun i => decide (∀ j ∈ s, f i j = true)) (s.card*(k+1)) by
    have he := h Finset.univ
    rw [Finset.card_univ] at he
    exact he.iff (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul]
    exact (available (hc true)).iff (by simp)
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul,←add_assoc]
    exact (ih.binary (hf j) Bool.and).iff (by simp [and_comm])

theorem equal_bits (hc : Constants A) (x y : I → Reg n)
    (hx : bits x ⊆ A) (hy : bits y ⊆ A) :
    Has A (fun i => decide (x i = y i)) (n*2) := by
  have he := every hc (fun i j => x i j == y i j)
    (fun j => (available (p:=fun i => x i j) (hx ⟨j,rfl⟩)).binary
      (available (p:=fun i => y i j) (hy ⟨j,rfl⟩)) (fun x y => x == y))
  rw [Fintype.card_fin] at he
  exact he.iff (by simp [funext_iff])

theorem constant_bits (hc : Constants A) (c : Reg n) :
    bits (fun _ : I => c) ⊆ A := by
  rintro _ ⟨j,rfl⟩
  exact hc _

theorem equals (hc : Constants A) {e : X ↪ Reg n} {x : I → X} [DecidableEq X]
    (hx : bits (fun i => e (x i)) ⊆ A) (y : X) :
    Has A (fun i => decide (x i = y)) (n*2) :=
  (equal_bits hc _ _ hx (constant_bits hc (e y))).iff (by simp [e.injective.eq_iff])

theorem bitwise {x : I → Reg n}
    (hx : ∀ j, Has A (fun i => x i j) k) : Net A (bits x) (n*k) := by
  have he := Net.all (fun j => ({fun i => x i j} : Signals I)) hx
  rw [Fintype.card_fin] at he
  refine he.right ?_
  rintro _ ⟨j,rfl⟩
  exact Set.mem_iUnion.mpr ⟨j,rfl⟩

end Qatlib.Papers.LindbladSim16.MainResults.Boolean
