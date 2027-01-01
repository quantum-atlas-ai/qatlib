/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.OddBoard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Intercalates and the two layers of the odd square

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {t : ℕ} {i j : Fin 3}

/-- A parallelogram of cells in the odd cyclic square in which all
four triples are valid is constant, even if distinctness is omitted. -/
theorem constant (x y : Fin 3 → High t) (hx : (outer t).valid x)
    (h : ∀ i, (outer t).valid (splice x y i)) : y = x := by
  have h₀ : balanced (splice x y 0) := h 0
  have h₁ : balanced (splice x y 1) := h 1
  have h₂ : balanced (splice x y 2) := h 2
  change balanced x at hx
  simp [balanced,total,splice] at hx h₀ h₁ h₂
  funext i
  apply Fin.ext
  fin_cases i <;> simp <;> omega

/-- Along a line of high label a, the h−a smallest labels in any
other direction correspond to cells of the first layer. -/
theorem lower (x : Cell (outer t)) (h : i ≠ j) :
    total x.val = 2*t ↔ (x.val j).val < 2*t+1-(x.val i).val := by
  obtain ⟨k,hi,hj⟩ := third i j h
  have hx : balanced x.val := x.property
  unfold balanced at hx
  rw [reorder x.val h hi hj] at hx ⊢
  omega

/-- The two layer sizes on a fixed line add up to the full order. -/
theorem layer_size (i : Fin 3) (a : High t) :
    Nat.card {x : Line (outer t) i a // total x.val.val = 2*t} = 2*t+1-a.val := by
  obtain ⟨j,hj⟩ := exists_ne i
  let e := onLine (outer t) hj.symm a
  let q (b : High t) := b.val < 2*t+1-a.val
  let u : {b // q b} ≃ Fin (2*t+1-a.val) :=
    { toFun := fun b => ⟨b.val.val,b.property⟩
      invFun := fun b => ⟨⟨b.val,by omega⟩,b.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (Nat.card_congr ((Equiv.subtypeEquiv e ?_).trans u)).trans (Nat.card_fin _)
  intro x
  change total x.val.val = 2*t ↔ (x.val.val j).val < 2*t+1-a.val
  rw [lower x.val hj.symm,x.property]

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
