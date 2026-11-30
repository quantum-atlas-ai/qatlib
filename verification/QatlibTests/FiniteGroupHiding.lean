/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.FiniteGroups.HiddenCosets.GeneratorLifts
import Qatlib.Foundations.FiniteGroups.HiddenCosets.OrthogonalOutputs
import Mathlib.Data.ZMod.Basic

/-! # Hidden cosets in the four-element group

The second-coordinate function on the product of two cyclic groups of order
two hides the proper first-coordinate subgroup. The test exercises both
same-coset and different-coset state outputs, and reconstructs the four-element
group from one image generator and one kernel generator.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.FiniteGroupHiding

open Qatlib.Foundations.FiniteGroups.HiddenCosets
open Qatlib.Foundations.FiniteGroups.HiddenCosets.Generators
open Qatlib.Foundations.FiniteGroups.HiddenCosets.Intersection

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev G := C₂ × C₂
private abbrev p : G →* C₂ := MonoidHom.snd C₂ C₂
private abbrev u : C₂ := Multiplicative.ofAdd (1 : ZMod 2)
private abbrev a : G := (u, 1)
private abbrev b : G := (1, u)

/-- The nonidentity element in the cyclic group of order two is distinct from the identity. -/
private theorem u_ne_one : u ≠ 1 := by decide

/-- Every element of the cyclic group of order two is the identity or the chosen generator. -/
private theorem two_cases (x : C₂) : x = 1 ∨ x = u := by
  revert x
  decide

/-- Second-coordinate projection hides the first-coordinate kernel. -/
private theorem projection_hides : Hides p.ker p := by
  intro x y
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]

/-- The chosen kernel element gives a distinct representative of the identity coset. -/
private theorem same_coset : a ∈ p.ker :=
  MonoidHom.mem_ker.mpr (show p a = 1 from rfl)

/-- The chosen lift is outside the kernel and hence represents a different coset. -/
private theorem other_coset : b ∉ p.ker :=
  fun h => u_ne_one (MonoidHom.mem_ker.mp h)

private noncomputable abbrev ψ (x : G) : EuclideanSpace ℂ C₂ :=
  EuclideanSpace.basisFun C₂ ℂ (p x)

/-- The basis-state outputs coincide on one nontrivial coset and have positive Euclidean
distance across the two cosets. -/
private theorem state_separation :
    a ≠ 1 ∧ ψ 1 = ψ a ∧ ‖ψ 1 - ψ b‖ = Real.sqrt 2 := by
  have h := projection_hides.orthogonal_basis_outputs
  exact ⟨fun heq => u_ne_one (congrArg Prod.fst heq),
    h.eq_of_mem 1 a (by simpa using same_coset),
    h.norm_sub_eq_sqrt_two (by simpa using other_coset)⟩

/-- The exact state outputs satisfy the positive-error premise, and a single threshold
classifies both pairs for all outputs satisfying that error bound. -/
private theorem robust_classification :
    ∃ ε t : ℝ, 0 < ε ∧ 0 < t ∧ (∀ x : G, ‖ψ x - ψ x‖ ≤ ε) ∧
      ∀ φ : G → EuclideanSpace ℂ C₂, (∀ x, ‖φ x - ψ x‖ ≤ ε) →
        ‖φ 1 - φ a‖ < t ∧ t ≤ ‖φ 1 - φ b‖ := by
  obtain ⟨ε, t, hε, ht, hsep⟩ := projection_hides.orthogonal_basis_outputs.uniform_separation
  refine ⟨ε, t, hε, ht, fun _ => by simpa using hε.le, ?_⟩
  intro φ hφ
  exact ⟨(hsep φ hφ 1 a).2 (by simpa using same_coset),
    le_of_not_gt fun h => other_coset (by simpa using (hsep φ hφ 1 b).1 h)⟩

/-- The right-translation criterion accepts the kernel generator and rejects the quotient lift. -/
private theorem concrete_translations :
    (∀ x : G, p x = p (x * a)) ∧ ¬ (∀ x : G, p x = p (x * b)) :=
  ⟨(projection_hides.right_translation_iff a).2 same_coset,
    mt (projection_hides.right_translation_iff b).1 other_coset⟩

/-- The first-coordinate generator spans the entire kernel of second-coordinate projection. -/
private theorem kernel_generated : listClosure [a] = p.ker := by
  refine le_antisymm ((Subgroup.closure_le (K := p.ker)).2 ?_) ?_
  · intro g hg
    have heq : g = a := by simpa using hg
    exact heq.symm ▸ same_coset
  · rintro ⟨x, y⟩ hy
    have hy' : y = 1 := MonoidHom.mem_ker.mp hy
    subst y
    rcases two_cases x with rfl | rfl
    · exact (listClosure [a]).one_mem
    · exact Subgroup.subset_closure (by simp)

/-- The image of the second-coordinate generator spans the image of the full group. -/
private theorem image_generated : listClosure ([b].map p) = (⊤ : Subgroup G).map p := by
  have hmap : (⊤ : Subgroup G).map p = ⊤ := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨(1, x), rfl⟩
  rw [hmap]
  refine top_unique (fun x _ => ?_)
  rcases two_cases x with rfl | rfl
  · exact (listClosure ([b].map p)).one_mem
  · apply Subgroup.subset_closure
    change u ∈ [p b]
    simp

/-- The image lift and kernel generator together generate the four-element group. -/
private theorem concrete_reconstruction : listClosure [b, a] = (⊤ : Subgroup G) :=
  list_closure_append_of_image_and_kernel p ⊤ [b] [a]
    (fun _ _ => Subgroup.mem_top _) image_generated (by simpa using kernel_generated)

/-- A left-coset intersection based at a nonidentity common point admits a generating list. -/
private theorem concrete_intersection :
    ∃ xs : List G, listClosure xs = p.ker ∧
      coset (1 : G) p.ker ∩ coset a ⊤ = coset a (listClosure xs) := by
  have ha : a ∈ coset (1 : G) p.ker ∩ coset a ⊤ := ⟨by simpa [coset] using same_coset,
    Subgroup.mem_top _⟩
  simpa using exists_list_closure_eq_coset_intersection p.ker ⊤ ha

/-- The ambient normal closure of the kernel generator is exactly the proper kernel. -/
private theorem concrete_normal_closure :
    ∃ xs : List G, listClosure xs = Subgroup.normalClosure {x : G | x ∈ [a]} ∧
      listClosure xs = p.ker := by
  obtain ⟨xs, hxs⟩ := exists_list_closure_eq_normal_closure [a]
  have heq : Subgroup.normalClosure {x : G | x ∈ [a]} = p.ker := by
    rw [← Subgroup.normalClosure_closure_eq_normalClosure]
    change Subgroup.normalClosure (↑(listClosure [a]) : Set G) = p.ker
    rw [kernel_generated, Subgroup.normalClosure_eq_self]
  exact ⟨xs, hxs, hxs.trans heq⟩

end QatlibTests.FiniteGroupHiding
