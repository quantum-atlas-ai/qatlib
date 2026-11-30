/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimensions of representation orbits

The linear span of the translates of a vector is a subrepresentation for any
acting monoid. In an irreducible representation a nonzero vector generates the
whole source, and the orbit span of its image under any intertwiner is the linear
range. A nonzero intertwiner has image orbit span of the same Mathlib finrank
as the source. For a finite acting monoid, its cardinality bounds the finrank of
every orbit span. Classifying Specht dimensions requires further results.
-/

@[expose] public section

namespace Qatlib.Foundations.SymGroupRep

open Representation

variable {K G V W : Type*} [Field K] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The subrepresentation spanned by the translates of a vector. -/
def orbitSpan (ρ : Representation K G V) (v : V) : Subrepresentation ρ where
  toSubmodule := Submodule.span K (Set.range fun g => ρ g v)
  apply_mem_toSubmodule g := by
    let S := Submodule.span K (Set.range fun a => ρ a v)
    have hle : S ≤ S.comap (ρ g) := Submodule.span_le.mpr (by
      rintro _ ⟨h, rfl⟩
      change ρ g (ρ h v) ∈ S
      exact Submodule.subset_span ⟨g * h, DFunLike.congr_fun (map_mul ρ g h) v⟩)
    intro w hw
    exact hle hw

/-- The vector is in its orbit span because the identity acts trivially. -/
theorem mem_orbitSpan (ρ : Representation K G V) (v : V) :
    v ∈ (orbitSpan ρ v).toSubmodule :=
  Submodule.subset_span ⟨1, by simp⟩

/-- The orbit span of a nonzero vector in an irreducible representation is the whole space. -/
theorem orbitSpan_eq_top (ρ : Representation K G V) [IsIrreducible ρ] {v : V}
    (hv : v ≠ 0) : orbitSpan ρ v = ⊤ := by
  refine (eq_bot_or_eq_top (orbitSpan ρ v)).resolve_left ?_
  intro h
  have hm := mem_orbitSpan ρ v
  rw [h] at hm
  change v ∈ (⊥ : Submodule K V) at hm
  exact hv (by simpa using hm)

/-- An intertwiner sends the span of an orbit onto the span of the image orbit. -/
theorem orbitSpan_map_eq {ρ : Representation K G V} {σ : Representation K G W}
    (f : IntertwiningMap ρ σ) (v : V) :
    (orbitSpan ρ v).toSubmodule.map f.toLinearMap = (orbitSpan σ (f v)).toSubmodule := by
  change (Submodule.span K (Set.range fun g => ρ g v)).map f.toLinearMap =
    Submodule.span K (Set.range fun g => σ g (f v))
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (IntertwiningMap.isIntertwining ρ σ f g v).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨ρ g v, ⟨g, rfl⟩, IntertwiningMap.isIntertwining ρ σ f g v⟩

/-- The image of an irreducible representation is spanned by the orbit of the
image of any nonzero vector. -/
theorem orbitSpan_image_eq_range {ρ : Representation K G V} {σ : Representation K G W}
    [IsIrreducible ρ] (f : IntertwiningMap ρ σ) {v : V} (hv : v ≠ 0) :
    (orbitSpan σ (f v)).toSubmodule = LinearMap.range f.toLinearMap := by
  rw [← orbitSpan_map_eq, orbitSpan_eq_top ρ hv]
  exact Submodule.map_top _

/-- The image orbit span of a nonzero vector under a nonzero intertwiner has the same
finrank as its irreducible source. Mathlib assigns finrank zero in infinite
dimension. -/
theorem finrank_orbitSpan_image {ρ : Representation K G V} {σ : Representation K G W}
    [IsIrreducible ρ] (f : IntertwiningMap ρ σ) (hf : f ≠ 0) {v : V} (hv : v ≠ 0) :
    Module.finrank K (orbitSpan σ (f v)).toSubmodule = Module.finrank K V := by
  rw [orbitSpan_image_eq_range f hv]
  exact LinearMap.finrank_range_of_inj ((IsIrreducible.injective_or_eq_zero f).resolve_right hf)

/-- For a finite acting monoid, its cardinality bounds the finrank of every orbit span. -/
theorem finrank_orbitSpan_le_card [Fintype G] (ρ : Representation K G V) (v : V) :
    Module.finrank K (orbitSpan ρ v).toSubmodule ≤ Fintype.card G :=
  finrank_range_le_card (R := K) fun g => ρ g v

end Qatlib.Foundations.SymGroupRep
