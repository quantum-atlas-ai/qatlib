/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Qatlib.Foundations.Math.Algebra.FiniteGroups.HiddenCosets.Generators
public import Qatlib.Foundations.Math.Algebra.FiniteGroups.HiddenCosets.Intersection

@[expose] public section

/-! # Generators from coset intersections, homomorphic images, and conjugation

Lists of generators for a subgroup's image and its intersection with the kernel
can be combined using lifts in that subgroup. This is the algebraic
reconstruction used in [IvanyosMagniezSantha2003], Theorem 11. The normal closure
has an explicit finite generating list obtained by conjugation. The Public
intersection API also gives a generating-list description of any nonempty
intersection of left cosets. The constructions give no logarithmic list-size,
black-box runtime, or success probability guarantees.
-/

set_option autoImplicit false

namespace Qatlib.Foundations.FiniteGroups.HiddenCosets

open Qatlib.Foundations.FiniteGroups.HiddenCosets.Generators
open Qatlib.Foundations.FiniteGroups.HiddenCosets.Intersection

variable {G Q : Type*} [Group G] [Group Q]

/-- Concatenating generator lists generates the join of the two generated subgroups. -/
theorem list_closure_append (xs ys : List G) :
    listClosure (xs ++ ys) = listClosure xs ⊔ listClosure ys := by
  change Subgroup.closure {g | g ∈ xs ++ ys} = _
  simp only [List.mem_append]
  exact Subgroup.closure_union _ _

/-- Lifts in a subgroup of a generating list of its image, appended to generators of its
intersection with the kernel, generate that subgroup. -/
theorem list_closure_append_of_image_and_kernel (p : G →* Q) (H : Subgroup G)
    (lifts kernel : List G) (hlifts : ∀ g ∈ lifts, g ∈ H)
    (himage : listClosure (lifts.map p) = H.map p)
    (hkernel : listClosure kernel = H ⊓ p.ker) :
    listClosure (lifts ++ kernel) = H := by
  rw [list_closure_append, hkernel]
  have hle : listClosure lifts ≤ H := (Subgroup.closure_le (K := H)).2 hlifts
  refine le_antisymm (sup_le hle inf_le_left) ?_
  have hmap : (listClosure lifts).map p = H.map p := by
    rw [← himage]
    change (Subgroup.closure {g | g ∈ lifts}).map p = Subgroup.closure {q | q ∈ lifts.map p}
    rw [MonoidHom.map_closure]
    congr 1
    ext q
    exact List.mem_map.symm
  intro g hg
  have hi : p g ∈ (listClosure lifts).map p := by
    rw [hmap]
    exact Subgroup.mem_map_of_mem p hg
  obtain ⟨a, ha, heq⟩ := Subgroup.mem_map.mp hi
  have hk : a⁻¹ * g ∈ H ⊓ p.ker :=
    ⟨H.mul_mem (H.inv_mem (hle ha)) hg, by
      change p (a⁻¹ * g) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]⟩
  simpa only [mul_inv_cancel_left] using Subgroup.mul_mem_sup ha hk

/-- For a normal subgroup, quotient generators lifted to `H` can be appended to generators
of `H ∩ N` to generate `H`. -/
theorem list_closure_append_of_quotient (H N : Subgroup G) [N.Normal]
    (lifts kernel : List G) (hlifts : ∀ g ∈ lifts, g ∈ H)
    (himage : listClosure (lifts.map (QuotientGroup.mk' N)) = H.map (QuotientGroup.mk' N))
    (hkernel : listClosure kernel = H ⊓ N) :
    listClosure (lifts ++ kernel) = H :=
  list_closure_append_of_image_and_kernel (QuotientGroup.mk' N) H lifts kernel hlifts himage
    (by simpa only [QuotientGroup.ker_mk'] using hkernel)

/-- Conjugate every listed element by every listed conjugator. -/
def conjugateList (conjugators xs : List G) : List G :=
  xs.flatMap fun x => conjugators.map fun g => g * x * g⁻¹

/-- If the conjugator list contains every group element, the conjugate list generates the
normal closure of the original list in the ambient group. -/
theorem list_closure_conjugate_list (conjugators xs : List G)
    (hall : ∀ g, g ∈ conjugators) :
    listClosure (conjugateList conjugators xs) = Subgroup.normalClosure {x | x ∈ xs} := by
  change Subgroup.closure {g | g ∈ conjugateList conjugators xs} =
    Subgroup.closure (Group.conjugatesOfSet {x | x ∈ xs})
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, conjugateList, List.mem_flatMap, List.mem_map,
    Group.mem_conjugatesOfSet_iff, isConj_iff, hall, true_and]

/-- A finite group admits a list that generates the normal closure of a supplied list. -/
theorem exists_list_closure_eq_normal_closure [Fintype G] (xs : List G) :
    ∃ ys : List G, listClosure ys = Subgroup.normalClosure {x | x ∈ xs} :=
  ⟨conjugateList Finset.univ.toList xs,
    list_closure_conjugate_list _ xs (fun g => Finset.mem_toList.mpr (Finset.mem_univ g))⟩

/-- At any common point of two left cosets in a finite group, their intersection is the
left coset of a generating list for the intersection subgroup. -/
theorem exists_list_closure_eq_coset_intersection [Fintype G] (H K : Subgroup G) {x y z : G}
    (hz : z ∈ coset x H ∩ coset y K) :
    ∃ xs : List G, listClosure xs = H ⊓ K ∧
      coset x H ∩ coset y K = coset z (listClosure xs) := by
  obtain ⟨xs, hxs⟩ := hasGenerators (H ⊓ K)
  exact ⟨xs, hxs, by rw [hxs]; exact interAt H K x y z hz⟩

end Qatlib.Foundations.FiniteGroups.HiddenCosets
