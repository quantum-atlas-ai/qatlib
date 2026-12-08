/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Aut
public import Mathlib.Algebra.Group.End

/-!
# Scalar descriptions of cyclic actions

An additive automorphism of ZMod N is multiplication by its value at one. This
gives a pointwise scalar description of an action on a cyclic group.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Concepts.SemidirectHSP.CyclicActions

/-- Each action element acts by integer scalar multiplication on the additive factor. -/
def IsScalarAction {G : Type*} [Group G] {A : Type*} [AddGroup A]
    (φ : G →* MulAut (Multiplicative A)) : Prop :=
  ∀ g : G, ∃ μ : ℤ, ∀ a : A, φ g (Multiplicative.ofAdd a) = Multiplicative.ofAdd (μ • a)

/-- Applying a multiplicatively tagged automorphism agrees with applying its additive form. -/
lemma mulAut_ofAdd_apply {α : Type*} [AddGroup α] (f : MulAut (Multiplicative α)) (a : α) :
    f (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((MulAutMultiplicative α) f a) := rfl

/-- An additive automorphism of the residue ring is multiplication by the associated ring unit. -/
theorem eq_scalarMul_of_zmod (N : ℕ) (f : AddAut (ZMod N)) (x : ZMod N) :
    f x = (ZMod.AddAutEquivUnits N f).toMul * x := by
  have h1 : f = (ZMod.AddAutEquivUnits N).symm (ZMod.AddAutEquivUnits N f) :=
    (AddEquiv.symm_apply_apply _ _).symm
  conv_lhs => rw [h1]
  rw [ZMod.AddAutEquivUnits_symm_apply]
  rfl

/-- There is a ring unit implementing the given additive automorphism pointwise. -/
theorem exists_scalarMul_of_zmod (N : ℕ) (f : AddAut (ZMod N)) :
    ∃ μ : (ZMod N)ˣ, ∀ x : ZMod N, f x = μ * x :=
  ⟨(ZMod.AddAutEquivUnits N f).toMul, fun x => eq_scalarMul_of_zmod N f x⟩

/-- An automorphism of a finite cyclic group is multiplication by an integer residue. -/
lemma isScalar_of_mulAut {N : ℕ} [NeZero N] (f : MulAut (Multiplicative (ZMod N))) :
    ∃ μ : ℤ, ∀ a : ZMod N, f (Multiplicative.ofAdd a) = Multiplicative.ofAdd (μ • a) := by
  let af : AddAut (ZMod N) := Multiplicative.toAdd ((MulAutMultiplicative (ZMod N)) f)
  let u : (ZMod N)ˣ := (ZMod.AddAutEquivUnits N af).toMul
  refine ⟨((u : ZMod N).val : ℤ), fun a => ?_⟩
  rw [mulAut_ofAdd_apply, eq_scalarMul_of_zmod N af,
    zsmul_eq_mul, Int.cast_natCast]
  simp [u, af]

/-- Any group action on a finite additive cyclic group is scalar. -/
theorem isScalarAction_of_zmod {G : Type*} [Group G] {N : ℕ} [NeZero N]
    (φ : G →* MulAut (Multiplicative (ZMod N))) : IsScalarAction φ := by
  intro g
  obtain ⟨μ, hμ⟩ := isScalar_of_mulAut (φ g)
  refine ⟨μ, fun a => ?_⟩
  rw [mulAut_ofAdd_apply]
  exact hμ a

end Qatlib.Concepts.SemidirectHSP.CyclicActions
