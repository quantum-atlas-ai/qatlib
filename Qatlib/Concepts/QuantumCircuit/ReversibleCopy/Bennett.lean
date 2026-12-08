/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Bennett reversible uncomputation

Compute into a work register, add the result to the copy register, and apply
the inverse computation. On an additive register with `y + y = 0`, the copy
operation is an involution. The cleanup restores the work register even when
its initial value is nonzero.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.QuantumCircuit.Bennett

variable {α β : Type*}

/-- Lift a permutation of the input and work registers without changing the copy register. -/
@[expose] public def lift (F : Equiv.Perm (α × β)) : Equiv.Perm (α × β × β) :=
  (Equiv.prodAssoc α β β).symm.trans
    ((F.prodCongr (Equiv.refl β)).trans (Equiv.prodAssoc α β β))

/-- Lift apply. -/
@[simp] public theorem lift_apply (F : Equiv.Perm (α × β)) (x : α) (y z : β) :
    lift F (x, y, z) = ((F (x, y)).1, (F (x, y)).2, z) := by
  simp [lift, Equiv.prodAssoc]

variable [AddCommGroup β]

/-- Add the work register to the copy register. -/
@[expose] public def copyFun (p : α × β × β) : α × β × β :=
  (p.1, p.2.1, p.2.2 + p.2.1)

/-- The copy operation is an involution when every work value is its own additive inverse. -/
public theorem copyFun_involutive (h2 : ∀ y : β, y + y = 0) :
    Function.Involutive (copyFun : (α × β × β) → α × β × β) := by
  intro p
  rcases p with ⟨x, y, z⟩
  simp only [copyFun, Prod.mk.injEq]
  refine ⟨trivial, trivial, ?_⟩
  calc z + y + y = z + (y + y) := by abel
    _ = z + 0 := by rw [h2]
    _ = z := by abel

/-- The copy operation as a permutation. -/
@[expose] public def copyPerm (h2 : ∀ y : β, y + y = 0) : Equiv.Perm (α × β × β) :=
  Function.Involutive.toPerm copyFun (copyFun_involutive h2)

/-- Copy perm apply. -/
@[simp] public theorem copyPerm_apply (h2 : ∀ y : β, y + y = 0) (x : α) (y z : β) :
    copyPerm h2 (x, y, z) = (x, y, z + y) := rfl

/-- Compose the computation, copy, and inverse computation. -/
@[expose] public def bennett (h2 : ∀ y : β, y + y = 0) (F : Equiv.Perm (α × β)) :
    Equiv.Perm (α × β × β) :=
  (lift F).trans ((copyPerm h2).trans (lift F.symm))

/-- Starting with two empty registers leaves the result in the copy register
and restores the work register to zero. -/
public theorem bennett_apply (h2 : ∀ y : β, y + y = 0) (F : Equiv.Perm (α × β))
    (x : α) (f : α → β) (hF : ∀ x, F (x, (0 : β)) = (x, f x)) :
    bennett h2 F (x, (0 : β), (0 : β)) = (x, (0 : β), f x) := by
  have hFz : ∀ x, F.symm (x, f x) = (x, (0 : β)) := by
    intro x
    rw [← hF]
    simp
  simp [bennett, hF, hFz]

/-- Read the cleaned work register and copied result separately. -/
public theorem bennett_garbage_free
    (h2 : ∀ y : β, y + y = 0) (F : Equiv.Perm (α × β))
    (x : α) (f : α → β) (hF : ∀ x, F (x, (0 : β)) = (x, f x)) :
    (bennett h2 F (x, (0 : β), (0 : β))).2.1 = 0 ∧
      (bennett h2 F (x, (0 : β), (0 : β))).2.2 = f x := by
  rw [bennett_apply h2 F x f hF]
  exact ⟨rfl, rfl⟩

/-- The count for a computation of cost `g`, a copy of cost `c`, and an
inverse computation of cost `g` is `2 * g + c`. -/
public theorem bennett_gate_count (g c : ℕ) : 2 * g + c = g + c + g := by
  rw [two_mul, add_right_comm]

/-- The work register is restored to its supplied initial value. -/
public theorem bennett_apply_of (h2 : ∀ y : β, y + y = 0) (F : Equiv.Perm (α × β))
    (x : α) (y0 : β) (f : α → β) (hF : F (x, y0) = (x, f x)) :
    bennett h2 F (x, y0, (0 : β)) = (x, y0, f x) := by
  have hFz : F.symm (x, f x) = (x, y0) := by
    rw [← hF]
    simp
  simp [bennett, hF, hFz]

end Qatlib.Concepts.QuantumCircuit.Bennett
