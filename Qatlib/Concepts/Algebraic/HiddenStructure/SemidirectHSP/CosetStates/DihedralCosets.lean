/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.GroupActions.DihedralAction

/-!
# Reflection cosets and coordinate kets

Models a reflection and its left cosets in the inversion semidirect product,
and gives coordinate ket and outer-product identities for coset states.
-/

@[expose] public section

set_option autoImplicit false

open ComplexOrder ComplexConjugate Complex Matrix Finset

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.DihedralCosets

section Dihedral

variable (N : ℕ) [NeZero N]

/-- The two factors give a finite enumeration of the dihedral elements. -/
instance instFintypeD : Fintype (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- The reflection with zero cyclic coordinate and nonzero complement coordinate. -/
def reflElt : Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N := ⟨1, Multiplicative.ofAdd 1⟩

omit [NeZero N] in
/-- Squaring the reflection gives the group identity. -/
lemma reflElt_sq : reflElt N * reflElt N = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left]
    show (1 : Multiplicative (ZMod N)) *
      Qatlib.Concepts.SemidirectHSP.CyclicActions.dihedralAction N (Multiplicative.ofAdd 1) (1 : Multiplicative (ZMod N)) = 1
    rw [map_one, one_mul]
  · rw [SemidirectProduct.mul_right]
    show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = (1 : Multiplicative (ZMod 2))
    have h : (((1 : ZMod 2)) + 1) = 0 := by decide
    rw [← ofAdd_add, h, ofAdd_zero]

omit [NeZero N] in
/-- The reflection is its own inverse. -/
lemma reflElt_inv : (reflElt N)⁻¹ = reflElt N := inv_eq_iff_mul_eq_one.mpr (reflElt_sq N)

omit [NeZero N] in
/-- The reflection generates a subgroup whose elements are the identity and the reflection. -/
lemma mem_reflElt_zpowers {g} (hg : g ∈ Subgroup.zpowers (reflElt N)) :
    g = 1 ∨ g = reflElt N := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg
  subst hm
  clear hg
  induction m using Int.induction_on with
  | zero => exact Or.inl (zpow_zero _)
  | succ n ih =>
    rw [_root_.zpow_add, zpow_one]
    rcases ih with h | h
    · rw [h, one_mul]; exact Or.inr rfl
    · rw [h, reflElt_sq]; exact Or.inl rfl
  | pred n ih =>
    have hshift : (((-↑n : ℤ)) - 1) = -↑n + (-1 : ℤ) := by ring
    rw [hshift, _root_.zpow_add, _root_.zpow_neg_one, reflElt_inv]
    rcases ih with h | h
    · rw [h, one_mul]; exact Or.inr rfl
    · rw [h, reflElt_sq]; exact Or.inl rfl

/-- The element with the chosen cyclic and complement coordinates. -/
def cosetRep (d : ZMod N) (t : ZMod 2) : Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N :=
  ⟨Multiplicative.ofAdd d, Multiplicative.ofAdd t⟩

omit [NeZero N] in
/-- Multiplying by the reflection toggles only the complement coordinate. -/
lemma cosetRep_mul_reflElt (d : ZMod N) (t : ZMod 2) :
    cosetRep N d t * reflElt N = cosetRep N d (t + 1) := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left]
    show Multiplicative.ofAdd d *
      Qatlib.Concepts.SemidirectHSP.CyclicActions.dihedralAction N (Multiplicative.ofAdd t) (1 : Multiplicative (ZMod N))
      = Multiplicative.ofAdd d
    rw [map_one, mul_one]
  · rw [SemidirectProduct.mul_right]
    show Multiplicative.ofAdd t * Multiplicative.ofAdd 1 = Multiplicative.ofAdd (t + 1)
    exact ofAdd_add _ _

omit [NeZero N] in
/-- Equal representatives have equal cyclic coordinates. -/
lemma cosetRep_left_injective (t t' : ZMod 2) {d d' : ZMod N}
    (hc : cosetRep N d t = cosetRep N d' t') : d = d' := by
  exact Multiplicative.ofAdd.injective
    (show Multiplicative.ofAdd d = Multiplicative.ofAdd d' from
      congrArg SemidirectProduct.left hc)

/-- The coordinate ket supported at the specified index. -/
def ketOf {n : Type} [DecidableEq n] (g : n) : n → ℂ :=
  fun i => if i = g then 1 else 0

/-- The coordinate ket takes value one at its index. -/
lemma ketOf_self {n : Type} [DecidableEq n] (g : n) : ketOf g g = 1 := by
  rw [ketOf]
  exact ite_eq_left rfl

/-- The coordinate ket vanishes at a different index. -/
lemma ketOf_ne {n : Type} [DecidableEq n] {g i : n} (h : i ≠ g) : ketOf g i = 0 := ite_eq_right h

/-- The rank-one matrix formed by a vector and its conjugate transpose. -/
def ketBra {n : Type} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => v i * conj (v j)

/-- The rank-one matrix is the product of one amplitude and a conjugate amplitude. -/
lemma ketBra_apply {n : Type} (v : n → ℂ) (i j : n) :
    ketBra v i j = v i * conj (v j) := rfl

/-- The rank-one projections onto distinct coordinate kets multiply to zero. -/
lemma ketBra_ketOf_mul_zero {n : Type} [Fintype n] [DecidableEq n] {g h : n} (hne : g ≠ h) :
    ketBra (ketOf g) * ketBra (ketOf h) = 0 := by
  funext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hi : i = g
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    simp only [ketBra_apply, ketOf]
    rw [ite_eq_left hi]
    by_cases hk : k = g
    · rw [ite_eq_left hk, ite_eq_right (fun hc : k = h => hne (hk.symm.trans hc))]
      simp
    · rw [ite_eq_right hk, map_zero (starRingEnd ℂ), mul_zero, zero_mul]
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    simp only [ketBra_apply, ketOf]
    rw [ite_eq_right hi]
    simp

example (d d' : ZMod N) (t t' : ZMod 2) (h : d ≠ d') :
    ketBra (ketOf (cosetRep N d t)) * ketBra (ketOf (cosetRep N d' t')) = 0 :=
  ketBra_ketOf_mul_zero (by
    intro hEq
    exact h (cosetRep_left_injective N t t' hEq))

end Dihedral

end Qatlib.Concepts.SemidirectHSP.DihedralCosets
