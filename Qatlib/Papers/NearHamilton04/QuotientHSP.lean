/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Basic
public import Qatlib.Papers.NonAbelianHSP01.MainResults.Defs
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.NormalizerLift

/-!
# Hidden-subgroup recovery in near-Hamiltonian groups

[Gavinsky2004], §2–4 and Figures 1–2
([author manuscript](https://users.math.cas.cz/~gavinsky/papers/HSP-Near-Ham.pdf)).
The normal hidden-subgroup routine and generated-subgroup membership are
explicit interfaces. The finite quotient test and final generator check apply
to complete enumeration and to any sampled list whose accepted points
generate the projected hidden subgroup.
-/

@[expose] public section

namespace Qatlib.Papers.NearHamilton04.QuotientHSP

open Qatlib.Concepts.HspRecovery.NormalizerLift
open Qatlib.Papers.NonAbelianHSP01.MainResults (Encoding HiddenSubgroupInstance)

variable {G X : Type*} [Group G]

universe u v

/-- Access to encoded group operations and membership in a subgroup given by generators. -/
structure GroupAccess (G : Type u) [Group G] where
  encoding : Encoding.{u, v} G
  mul : encoding.Code → encoding.Code → encoding.Code
  inv : encoding.Code → encoding.Code
  mul_correct : ∀ {a b g h}, encoding.decode a = some g → encoding.decode b = some h →
    encoding.decode (mul a b) = some (g * h)
  inv_correct : ∀ {a g}, encoding.decode a = some g → encoding.decode (inv a) = some g⁻¹
  member : Finset G → G → Bool
  member_correct : ∀ S g, member S g = true ↔ g ∈ Subgroup.closure (S : Set G)

/-- The polynomial index promise with the integer bit length of the group order.
The same constants can be fixed across a family of inputs. -/
noncomputable def PolynomialIndexBound [Fintype G] (K : Subgroup G) (C k : ℕ) : Prop :=
  K.index ≤ C * (Nat.log2 (Fintype.card G) + 1) ^ k

/-- The subgroup on which the normal routine is queried for one quotient point. -/
def cyclicLift (x : NormQuotient G) : Subgroup G :=
  (Subgroup.closure {x}).comap (project G)

/-- The reduction accepts any backend satisfying the normal routine's two
correctness guarantees for the oracle restricted to the supplied subgroup.
Soundness is conditional on a returned result. Completeness assumes a correct
run for subgroups of the hidden subgroup's normalizer, including the final preimage. -/
structure NormalRoutine (I : HiddenSubgroupInstance G X) where
  run : (U : Subgroup G) → (U → X) → Option (Finset G)
  sound : ∀ U S, run U (fun u => I.f u) = some S →
    Subgroup.closure (S : Set G) ≤ I.H ⊓ U
  complete : ∀ U, U ≤ Subgroup.normalizer I.H →
    ∃ S, run U (fun u => I.f u) = some S ∧ Subgroup.closure (S : Set G) = I.H ⊓ U

/-- The membership oracle tests whether the normal routine's generators meet
the given coset, via the union of those generators and generators of `M_G`. -/
def accept [DecidableEq G] (A : GroupAccess G) (I : HiddenSubgroupInstance G X)
    (N : NormalRoutine I) (M : Finset G) (representative : NormQuotient G → G)
    (x : NormQuotient G) : Bool :=
  match N.run (cyclicLift x) (fun u => I.f u) with
  | none => false
  | some S => A.member (S ∪ M) (representative x)

/-- The sample is retained exactly when it belongs to the projected hidden subgroup. -/
theorem accept_eq_true_iff [DecidableEq G] (A : GroupAccess G)
    (I : HiddenSubgroupInstance G X) (N : NormalRoutine I) (M : Finset G)
    (hM : Subgroup.closure (M : Set G) = normalizerIntersection G)
    (representative : NormQuotient G → G)
    (hrep : ∀ x, project G (representative x) = x) (x : NormQuotient G) :
    accept A I N M representative x = true ↔ x ∈ I.H.map (project G) := by
  have htest (S : Finset G) :
      A.member (S ∪ M) (representative x) = true ↔
        x ∈ (Subgroup.closure (S : Set G)).map (project G) := by
    rw [A.member_correct, Finset.coe_union, Subgroup.closure_union, hM,
      ← project_mem_image_iff, hrep]
  constructor
  · unfold accept
    split
    · simp
    · rename_i S hS
      exact fun ha => Subgroup.map_mono ((N.sound _ S hS).trans inf_le_left) ((htest S).mp ha)
  · intro hx
    have hcyclic : cyclicLift x ≤ I.H ⊔ normalizerIntersection G := by
      rw [← comap_project_image]
      apply Subgroup.comap_mono
      rw [Subgroup.closure_le]
      exact Set.singleton_subset_iff.mpr hx
    obtain ⟨S, hS, hclosure⟩ := N.complete _ (hcyclic.trans (product_le_normalizer I.H))
    unfold accept
    rw [hS]
    apply (htest S).mpr
    rw [hclosure]
    obtain ⟨g, hg, hπ⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.mem_map.mpr ⟨g,
      ⟨hg, (show project G g ∈ Subgroup.closure ({x} : Set (NormQuotient G)) by
        rw [hπ]
        exact Subgroup.subset_closure rfl)⟩, hπ⟩

/-- Run the source reduction with a finite batch of quotient points. -/
def recover [DecidableEq G] (A : GroupAccess G) (I : HiddenSubgroupInstance G X)
    (N : NormalRoutine I) (M : Finset G) (representative : NormQuotient G → G)
    (draws : Finset (NormQuotient G)) : Option (Finset G) :=
  let accepted := draws.filter fun x => accept A I N M representative x = true
  let U := (Subgroup.closure (accepted : Set (NormQuotient G))).comap (project G)
  N.run U (fun u => I.f u)

/-- If the accepted quotient points generate the projected hidden subgroup,
the final call returns generators of the original hidden subgroup. -/
theorem recover_generates [DecidableEq G] (A : GroupAccess G)
    (I : HiddenSubgroupInstance G X) (N : NormalRoutine I) (M : Finset G)
    (hM : Subgroup.closure (M : Set G) = normalizerIntersection G)
    (representative : NormQuotient G → G)
    (hrep : ∀ x, project G (representative x) = x)
    (draws : Finset (NormQuotient G))
    (hgen : Subgroup.closure ((draws : Set (NormQuotient G)) ∩
      (I.H.map (project G) : Set (NormQuotient G))) = I.H.map (project G)) :
    ∃ S, recover A I N M representative draws = some S ∧
      Subgroup.closure (S : Set G) = I.H := by
  have hfilter :
      (↑(draws.filter fun x => accept A I N M representative x = true) :
        Set (NormQuotient G)) = (draws : Set (NormQuotient G)) ∩ I.H.map (project G) := by
    ext x
    simp only [Finset.mem_filter, Set.mem_inter_iff, SetLike.mem_coe,
      accept_eq_true_iff A I N M hM representative hrep]
  have hU : (Subgroup.closure (↑(draws.filter fun x =>
      accept A I N M representative x = true) : Set (NormQuotient G))).comap (project G) =
      I.H ⊔ normalizerIntersection G := by
    rw [hfilter, hgen, comap_project_image]
  obtain ⟨S, hrun, hS⟩ := N.complete _ (product_le_normalizer I.H)
  refine ⟨S, ?_, by simpa using hS⟩
  exact (congrArg (fun U : Subgroup G => N.run U (fun u => I.f u)) hU).trans hrun

/-- Enumerating the whole quotient, as in Figure 1, yields the required generators. -/
theorem recover_univ_generates [DecidableEq G] [Fintype (NormQuotient G)]
    (A : GroupAccess G) (I : HiddenSubgroupInstance G X) (N : NormalRoutine I)
    (M : Finset G) (hM : Subgroup.closure (M : Set G) = normalizerIntersection G)
    (representative : NormQuotient G → G)
    (hrep : ∀ x, project G (representative x) = x) :
    ∃ S, recover A I N M representative Finset.univ = some S ∧
      Subgroup.closure (S : Set G) = I.H :=
  recover_generates A I N M hM representative hrep Finset.univ (by
    rw [Finset.coe_univ, Set.univ_inter, Subgroup.closure_eq])

/-- An unfinished generating set leaves at least a `1/(2*d)` fraction of the
quotient elements available to enlarge it, expressed by cross multiplication. -/
theorem extending_draw_cardinality [Finite G] (H : Subgroup G)
    (K : Subgroup (NormQuotient G)) (hK : K < H.map (project G)) {d : ℕ}
    (hd : (H ⊔ normalizerIntersection G).index ≤ d) :
    Nat.card (NormQuotient G) ≤ 2 * d * (Nat.card (H.map (project G)) - Nat.card K) :=
  card_le_twice_gap hK ((image_index H).le.trans hd)

end Qatlib.Papers.NearHamilton04.QuotientHSP
