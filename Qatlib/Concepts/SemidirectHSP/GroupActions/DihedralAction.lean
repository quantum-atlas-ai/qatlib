/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.AddAut
public import Mathlib.Data.ZMod.Basic

/-!
# The inversion action on a cyclic group

The two-element complement acts on the additive group of ZMod N by identity or
negation. Multiplicative type tags allow the use of Mathlib's semidirect product.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Concepts.SemidirectHSP.CyclicActions

/-- The elements of the two-element residue ring are zero and one. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  exact Fin.cases (Or.inl rfl) (fun i => Or.inr (by
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    rfl)) (a : Fin 2)

/-- Every multiplicatively tagged value has an additive representative. -/
theorem eq_ofAdd {α : Type*} (x : Multiplicative α) : ∃ y : α, x = Multiplicative.ofAdd y :=
  ⟨Multiplicative.toAdd x, rfl⟩

/-- The multiplicatively tagged two-element group has the representatives zero and one. -/
theorem mult_zmod_two_cases (a : Multiplicative (ZMod 2)) :
    a = Multiplicative.ofAdd 0 ∨ a = Multiplicative.ofAdd 1 := by
  rcases zmod_two_cases (Multiplicative.toAdd a) with h | h
  · exact Or.inl (by rw [← ofAdd_toAdd a, h])
  · exact Or.inr (by rw [← ofAdd_toAdd a, h])

/-- The ring unit for negation has value and inverse both equal to minus one. -/
def negUnit (N : ℕ) : (ZMod N)ˣ :=
  Units.mk (-1 : ZMod N) (-1) (by simp) (by simp)

/-- Coercing the negation unit to the residue ring gives minus one. -/
lemma coe_negUnit (N : ℕ) : (negUnit N : ZMod N) = -1 := rfl

/-- The automorphism of the additive cyclic group induced by negation. -/
def negMulAut (N : ℕ) : MulAut (Multiplicative (ZMod N)) :=
  AddEquiv.toMultiplicative (AddAut.mulLeft (negUnit N))

/-- Apply negation by multiplying the underlying residue by minus one. -/
lemma negMulAut_ofAdd (N : ℕ) (a : ZMod N) :
    negMulAut N (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((-1 : ZMod N) * a) := by
  have h1 : negMulAut N (Multiplicative.ofAdd a)
      = Multiplicative.ofAdd ((negUnit N : ZMod N) * a) := rfl
  rw [h1, coe_negUnit]

/-- Composing the negation automorphism with itself gives the identity. -/
lemma negMulAut_mul_self (N : ℕ) : negMulAut N * negMulAut N = 1 := by
  ext x
  show negMulAut N (negMulAut N x) = x
  rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from rfl,
    negMulAut_ofAdd, negMulAut_ofAdd]
  simp

/-- Choose identity or negation according to the complement coordinate. -/
def dihedralFun (N : ℕ) (b : Multiplicative (ZMod 2)) : MulAut (Multiplicative (ZMod N)) :=
  if Multiplicative.toAdd b = 0 then 1 else negMulAut N

/-- The action function respects multiplication in the complement. -/
lemma dihedralFun_mul (N : ℕ) (a b : Multiplicative (ZMod 2)) :
    dihedralFun N (a * b) = dihedralFun N a * dihedralFun N b := by
  rcases mult_zmod_two_cases a with rfl | rfl <;>
    rcases mult_zmod_two_cases b with rfl | rfl
  · simp [dihedralFun]
  · simp [dihedralFun]
  · simp [dihedralFun]
  ·
    have hab : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1
        = Multiplicative.ofAdd 0 := by
      show Multiplicative.ofAdd ((1 : ZMod 2) + 1) = _
      rw [show ((1 : ZMod 2) + 1) = 0 from by decide]
    rw [hab]
    simp [dihedralFun, negMulAut_mul_self]

/-- The homomorphism encoding the inversion action of the two-element complement. -/
def dihedralAction (N : ℕ) : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod N)) where
  toFun := dihedralFun N
  map_one' := by simp [dihedralFun]
  map_mul' := dihedralFun_mul N

/-- The semidirect product of a cyclic group by the two-element inversion action. -/
abbrev DihedralSemidirect (N : ℕ) :=
  Multiplicative (ZMod N) ⋊[dihedralAction N] (Multiplicative (ZMod 2))

/-- The zero complement coordinate acts by the identity automorphism. -/
lemma dihedralAction_zero (N : ℕ) :
    dihedralAction N (Multiplicative.ofAdd 0) = 1 := by
  show dihedralFun N (Multiplicative.ofAdd 0) = 1
  simp [dihedralFun]

/-- The one complement coordinate acts by the negation automorphism. -/
@[simp] lemma dihedralAction_one (N : ℕ) :
    dihedralAction N (Multiplicative.ofAdd 1) = negMulAut N := by
  show dihedralFun N (Multiplicative.ofAdd 1) = negMulAut N
  simp [dihedralFun]

/-- The zero complement coordinate fixes every element. -/
lemma dihedralAction_zero_apply (N : ℕ) (a : ZMod N) :
    dihedralAction N (Multiplicative.ofAdd 0) (Multiplicative.ofAdd a)
      = Multiplicative.ofAdd a := by
  rw [dihedralAction_zero]
  simp

/-- The one complement coordinate negates every element. -/
lemma dihedralAction_one_apply (N : ℕ) (a : ZMod N) :
    dihedralAction N (Multiplicative.ofAdd 1) (Multiplicative.ofAdd a)
      = Multiplicative.ofAdd ((-1 : ZMod N) * a) := by
  rw [dihedralAction_one, negMulAut_ofAdd]

/-- The order of the semidirect product is twice the order of its cyclic factor. -/
lemma card_dihedralSemidirect (N : ℕ) :
    Nat.card (DihedralSemidirect N) = 2 * N := by
  rw [SemidirectProduct.card, ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod N)),
    ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod 2)), Nat.card_zmod, Nat.card_zmod]
  ring

end Qatlib.Concepts.SemidirectHSP.CyclicActions
