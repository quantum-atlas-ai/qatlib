/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lifting through the intersection of all subgroup normalizers

The intersection is normal and normalizes every subgroup. This makes a hidden
subgroup normal inside its product with the intersection and provides the
quotient and normality used by normal hidden-subgroup reductions.
-/

@[expose] public section

namespace Qatlib.Concepts.HspRecovery.NormalizerLift

variable {G : Type*} [Group G]

/-- The intersection of the normalizers of all subgroups of `G`. -/
def normalizerIntersection (G : Type*) [Group G] : Subgroup G :=
  ⨅ H : Subgroup G, Subgroup.normalizer H

/-- Every subgroup is normalized by the intersection. -/
theorem intersection_le_normalizer (H : Subgroup G) :
    normalizerIntersection G ≤ Subgroup.normalizer H :=
  iInf_le _ H

/-- Conjugation permutes the indexed normalizers and preserves their intersection. -/
instance intersection_normal : (normalizerIntersection G).Normal where
  conj_mem n hn g := by
    apply Subgroup.mem_iInf.mpr
    intro H
    let e : G ≃* G := MulAut.conj g
    let K := H.comap e.toMonoidHom
    have hnK := intersection_le_normalizer K hn
    have heK : K.map e.toMonoidHom = H :=
      Subgroup.map_comap_eq_self_of_surjective e.surjective H
    have hnMap : e n ∈ (Subgroup.normalizer K).map e.toMonoidHom :=
      ⟨n, hnK, rfl⟩
    have hnorm := (Subgroup.le_normalizer_map e.toMonoidHom) hnMap
    rwa [heK] at hnorm

/-- The product of a subgroup and the normalizer intersection normalizes the subgroup. -/
theorem product_le_normalizer (H : Subgroup G) :
    H ⊔ normalizerIntersection G ≤ Subgroup.normalizer H :=
  sup_le H.le_normalizer (intersection_le_normalizer H)

/-- The quotient by the intersection of subgroup normalizers. -/
abbrev NormQuotient (G : Type*) [Group G] :=
  G ⧸ normalizerIntersection G

/-- Projection onto the quotient by the normalizer intersection. -/
def project (G : Type*) [Group G] : G →* NormQuotient G :=
  QuotientGroup.mk' (normalizerIntersection G)

/-- Pulling the image of `H` back from the quotient gives its product with the kernel. -/
theorem comap_project_image (H : Subgroup G) :
    (H.map (project G)).comap (project G) = H ⊔ normalizerIntersection G := by
  rw [Subgroup.comap_map_eq]
  exact congrArg (H ⊔ ·) (QuotientGroup.ker_mk' (N := normalizerIntersection G))

/-- A quotient point meets `H` precisely when a representative lies in the product. -/
theorem project_mem_image_iff (H : Subgroup G) (g : G) :
    project G g ∈ H.map (project G) ↔ g ∈ H ⊔ normalizerIntersection G := by
  change g ∈ (H.map (project G)).comap (project G) ↔ _
  rw [comap_project_image]

/-- The index of the image in the quotient is the index of the lifted product. -/
theorem image_index (H : Subgroup G) :
    (H.map (project G)).index = (H ⊔ normalizerIntersection G).index := by
  rw [← comap_project_image, Subgroup.index_comap_of_surjective]
  exact QuotientGroup.mk'_surjective _

/-- A proper subgroup with index at most `d` for its overgroup leaves at
least a `1/(2*d)` fraction of ambient elements in the overgroup outside it. -/
theorem card_le_twice_gap [Finite G] {K P : Subgroup G} {d : ℕ}
    (hKP : K < P) (hd : P.index ≤ d) :
    Nat.card G ≤ 2 * d * (Nat.card P - Nat.card K) := by
  have hcard : Nat.card K * K.relIndex P = Nat.card P := by
    have h := (K.subgroupOf P).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKP.le).toEquiv] at h
    exact h
  have htwo : 2 ≤ K.relIndex P := by
    have hz : K.relIndex P ≠ 0 := (K.subgroupOf P).index_ne_zero_of_finite
    have ho : K.relIndex P ≠ 1 := fun h ↦ hKP.not_ge (Subgroup.relIndex_eq_one.mp h)
    omega
  have hdouble : 2 * Nat.card K ≤ Nat.card P := by
    rw [mul_comm, ← hcard]
    exact Nat.mul_le_mul_left _ htwo
  calc
    Nat.card G = Nat.card P * P.index := P.card_mul_index.symm
    _ ≤ (2 * (Nat.card P - Nat.card K)) * d := Nat.mul_le_mul (by omega) hd
    _ = _ := by ac_rfl

end Qatlib.Concepts.HspRecovery.NormalizerLift
