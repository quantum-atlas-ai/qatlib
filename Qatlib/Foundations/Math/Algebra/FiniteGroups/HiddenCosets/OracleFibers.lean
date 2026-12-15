/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.GroupTheory.Coset.Basic

@[expose] public section

/-! # Fibres of a hidden-subgroup oracle

Equal outputs of a hiding function are exactly membership in the same left coset
`xH`. This gives pointwise membership, right-translation stabilizers, and descent
to the left-coset space even for nonnormal subgroups. The statements are semantic
and require neither an efficient oracle implementation nor a group structure on
the coset space.
-/

set_option autoImplicit false

namespace Qatlib.Foundations.FiniteGroups.HiddenCosets

variable {G X Y : Type*} [Group G]

/-- The function is constant on each left coset of `H` and separates distinct left cosets. -/
def Hides (H : Subgroup G) (f : G → X) : Prop :=
  ∀ x y, f x = f y ↔ x⁻¹ * y ∈ H

/-- The quotient map to the left-coset space hides any subgroup, including a nonnormal one. -/
theorem hides_coset_projection (H : Subgroup G) : Hides H (QuotientGroup.mk (s := H)) :=
  fun _ _ => QuotientGroup.eq

/-- The identity fibre of a hiding function is the hidden subgroup. -/
theorem Hides.mem_iff {H : Subgroup G} {f : G → X} (hf : Hides H f) (g : G) :
    g ∈ H ↔ f 1 = f g := by
  simpa using (hf 1 g).symm

/-- A right translation preserves all outputs exactly when its multiplier belongs to the hidden
subgroup. -/
theorem Hides.right_translation_iff {H : Subgroup G} {f : G → X} (hf : Hides H f) (g : G) :
    (∀ x, f x = f (x * g)) ↔ g ∈ H := by
  constructor
  · intro h
    exact (hf.mem_iff g).2 (by simpa using h 1)
  · intro hg x
    exact (hf x (x * g)).2 (by simpa using hg)

/-- A left translation preserves all outputs exactly when every conjugate of its multiplier
lies in the hidden subgroup. -/
theorem Hides.left_translation_iff {H : Subgroup G} {f : G → X} (hf : Hides H f) (g : G) :
    (∀ x, f x = f (g * x)) ↔ ∀ x : G, x⁻¹ * g * x ∈ H := by
  exact forall_congr' fun x => (hf x (g * x)).trans (by rw [mul_assoc])

/-- A single function cannot hide two different subgroups. -/
theorem Hides.subgroup_unique {H K : Subgroup G} {f : G → X} (hH : Hides H f)
    (hK : Hides K f) : H = K := by
  ext g
  rw [hH.mem_iff, hK.mem_iff]

/-- The paired outputs of two hiding functions hide the intersection of their subgroups. -/
theorem Hides.prod {H K : Subgroup G} {f : G → X} {g : G → Y} (hf : Hides H f)
    (hg : Hides K g) : Hides (H ⊓ K) (fun x => (f x, g x)) := by
  intro x y
  rw [Prod.mk.injEq, hf, hg]
  rfl

/-- Restricting the domain along a group homomorphism hides the inverse image subgroup. -/
theorem Hides.comp_hom {D : Type*} [Group D] {H : Subgroup G} {f : G → X}
    (hf : Hides H f) (p : D →* G) : Hides (H.comap p) (f ∘ p) := by
  intro x y
  change f (p x) = f (p y) ↔ p (x⁻¹ * y) ∈ H
  rw [map_mul, map_inv]
  exact hf (p x) (p y)

/-- A hiding function factors through an injective labelling of the actual left-coset space. -/
def Hides.cosetEmbedding {H : Subgroup G} {f : G → X} (hf : Hides H f) :
    (G ⧸ H) ↪ X where
  toFun := Quotient.lift f (fun x y h => (hf x y).2 (QuotientGroup.leftRel_apply.mp h))
  inj' := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ x y =>
      intro h
      exact QuotientGroup.eq.mpr ((hf x y).mp h)

/-- The descended labelling returns the original oracle output at each representative. -/
@[simp] theorem Hides.cosetEmbedding_mk {H : Subgroup G} {f : G → X} (hf : Hides H f)
    (x : G) : hf.cosetEmbedding (QuotientGroup.mk x) = f x := rfl

end Qatlib.Foundations.FiniteGroups.HiddenCosets
