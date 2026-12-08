/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

@[expose] public section

/-!
# Marked indices from intermediate claws

[IwamaKawachi2003], Section 3.1, steps 2–3 and 6–7, checks membership
in a sorted value list. For a fixed list of sampled left indices, the
first marked right register is the image of the selected intermediate
claws. The one-to-one hypothesis counts marked indices by distinct
selected claws, even if the list arose from a tuple with repeated slots.
This module treats the basis predicate and its cardinality.

* [Journal article](https://doi.org/10.1007/BF03037306)
-/

namespace Qatlib.Papers.ThreeClaw03

variable {X Y Z W K : Type*} [DecidableEq X] [DecidableEq Y]

/-- Keep the intermediate claws whose left index is among the sampled indices. -/
def selectedClaws (claws : Finset K) (left : K → X) (sample : Finset X) : Finset K :=
  claws.filter fun k => left k ∈ sample

/-- The marked right indices are the right endpoints of the selected intermediate claws. -/
def markedRight (claws : Finset K) (left : K → X) (right : K → Y)
    (sample : Finset X) : Finset Y :=
  (selectedClaws claws left sample).image right

/-- A complete, sound intermediate list gives exactly the Grover marking predicate
of step 3. -/
theorem mem_marked_right_iff (claws : Finset K) (left : K → X) (right : K → Y)
    (f : X → W) (g : Y → W)
    (hsound : ∀ k ∈ claws, f (left k) = g (right k))
    (hcomplete : ∀ x y, f x = g y → ∃ k ∈ claws, left k = x ∧ right k = y)
    (sample : Finset X) (y : Y) :
    y ∈ markedRight claws left right sample ↔ ∃ x ∈ sample, f x = g y := by
  simp only [markedRight, selectedClaws, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨k, ⟨hk, hx⟩, rfl⟩
    exact ⟨left k, hx, hsound k hk⟩
  · rintro ⟨x, hx, heq⟩
    obtain ⟨k, hk, hleft, hright⟩ := hcomplete x y heq
    exact ⟨k, ⟨hk, hleft ▸ hx⟩, hright⟩

/-- With distinct right endpoints, the number of marked basis states is
the number of selected intermediate claws. -/
theorem card_marked_right (claws : Finset K) (left : K → X) (right : K → Y)
    (hright : Function.Injective right) (sample : Finset X) :
    (markedRight claws left right sample).card = (selectedClaws claws left sample).card :=
  Finset.card_image_of_injective _ hright

/-- A third-register match extends a selected intermediate claw to a full claw. -/
theorem exists_claw_of_marked_match (claws : Finset K) (left : K → X) (right : K → Y)
    (f : X → W) (g : Y → W) (h : Z → W)
    (hsound : ∀ k ∈ claws, f (left k) = g (right k))
    (sample : Finset X) {y : Y} {z : Z}
    (hy : y ∈ markedRight claws left right sample) (hz : g y = h z) :
    ∃ x ∈ sample, f x = g y ∧ g y = h z := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
  have hk' := Finset.mem_filter.mp hk
  exact ⟨left k, hk'.2, hsound k hk'.1, hz⟩

end Qatlib.Papers.ThreeClaw03
