/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliSetting
import Qatlib.Papers.QImagTime19.MainResults.LayerColoring

/-!
# Grouping Pauli products at bounded site incidence

We apply the same elementary coloring argument used to order the
Trotter terms to the products requested for the sparse fit on p. 2
of arXiv:1901.07653v3. Only the generator words enter the incidence
hypothesis. Spatial diameter by itself is not used as a counting rule.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PauliGrouping

open PauliWords PauliProducts SparseFit PauliSetting

variable {d p r : ℕ} {W : Finset (Word d)}

/-- The words touching a given physical site. -/
def atSite (W : Finset (Word d)) (i : Fin d) : Finset (Word d) :=
  W.filter fun w => i ∈ support w

/-- At most r available generators act nontrivially on each site. -/
def Incidence (W : Finset (Word d)) (r : ℕ) : Prop := ∀ i, (atSite W i).card ≤ r

/-- Each nonzero word can be charged to a site. The identity may also occur. -/
theorem count (hr : Incidence W r) : W.card ≤ d * r + 1 := by
  let U := Finset.univ.biUnion (atSite W)
  have hs : W ⊆ insert 0 U := by
    intro w hw
    by_cases h : w = 0
    · exact Finset.mem_insert.mpr (Or.inl h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩⟩)
  refine (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans ?_)
  apply Nat.add_le_add_right
  calc
    U.card ≤ ∑ i, (atSite W i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, r := Finset.sum_le_sum fun i _ => hr i
    _ = _ := by simp

/-- The overlap count for a word includes the word itself when nontrivial. -/
theorem degree (hp : Sparse p W) (hr : Incidence W r) {u : Word d} (hu : u ∈ W) :
    (W.filter fun v => ¬ Disjoint (support u) (support v)).card ≤ p * r := by
  have hs : W.filter (fun v => ¬ Disjoint (support u) (support v)) ⊆
      (support u).biUnion (atSite W) := by
    intro v hv
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hv
    obtain ⟨i,hi,hv⟩ := Finset.not_disjoint_iff.mp h'
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨h,hv⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ ∑ i ∈ support u, (atSite W i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ support u, r := Finset.sum_le_sum fun i _ => hr i
    _ = (support u).card * r := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hp u hu)

/-- Simultaneous measurements of disjoint words need only one tensor basis
per color, even for arbitrary entangled input. -/
theorem palette (hp : Sparse p W) (hr : Incidence W r) :
    ∃ A : Finset (Word d), A.card ≤ p*r+1 ∧ ∀ w ∈ W, ∃ a ∈ A, Reads a w := by
  classical
  let e := (Fintype.equivFin ↥W).symm
  let T := fun i => support (e i).val
  have hd (i) :
      (Finset.univ.filter fun j => ¬ Disjoint (T i) (T j)).card < p*r+1 := by
    apply Nat.lt_succ_of_le
    refine le_trans ?_ (degree hp hr (e i).property)
    refine Finset.card_le_card_of_injOn (fun j => (e j).val) ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(e j).property,(Finset.mem_filter.mp hj).2⟩
    · exact fun _ _ _ _ he => e.injective (Subtype.ext he)
  obtain ⟨c,hc⟩ := LayerColoring.greedy (Nat.succ_pos _) T hd Finset.univ
  let words (z : Fin (p*r+1)) := Finset.univ.filter fun i => c i = z
  let axis (z : Fin (p*r+1)) : Word d := fun x => ∑ j ∈ words z, (e j).val x
  refine ⟨Finset.univ.image axis, Finset.card_image_le.trans (by simp),?_⟩
  intro w hw
  obtain ⟨i,he⟩ := e.surjective ⟨w,hw⟩
  have hw' : (e i).val = w := congrArg Subtype.val he
  refine ⟨axis (c i),Finset.mem_image.mpr ⟨c i,Finset.mem_univ _,rfl⟩,?_⟩
  rw [← hw']
  intro x
  by_cases h : (e i).val x = 0
  · exact Or.inl h
  right
  unfold axis
  symm
  refine Finset.sum_eq_single i ?_ (by simp [words])
  intro j hj hji
  by_contra hn
  have hit : ¬ Disjoint (T j) (T i) :=
    Finset.not_disjoint_iff.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  exact hc j (Finset.mem_univ _) i (Finset.mem_univ _) hji hit (Finset.mem_filter.mp hj).2

/-- Products have no nonidentity positions outside the union of their supports. -/
theorem support_product (v w : Word d) : support (combine v w) ⊆ support v ∪ support w := by
  intro i hi
  contrapose! hi
  have he : v i = 0 ∧ w i = 0 := by simpa [support] using hi
  have hz : combine v w i = 0 := by rw [combine, he.1, he.2]; rfl
  simp [support,hz]

/-- Pauli products for the Gram block, including a possible identity row. -/
def pairs (W : Finset (Word d)) := ((insert 0 W) ×ˢ W).image fun e => combine e.1 e.2

/-- The weight doubles at most when forming products. -/
theorem sparse_pairs (hp : Sparse p W) : Sparse (2*p) (pairs W) := by
  rintro _ hx
  obtain ⟨⟨u,v⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
  have h₁ : (support u).card ≤ p := by
    rcases Finset.mem_insert.mp hu with h|h
    · change u = 0 at h
      simp [h,support]
    · exact hp _ h
  rw [two_mul]
  exact (Finset.card_le_card (support_product u v)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h₁ (hp _ hv)))

/-- Each incident generator contributes at most one row and one column
of requested products per candidate word. -/
theorem incident_pairs (hr : Incidence W r) : Incidence (pairs W) (2*r*(W.card+1)) := by
  intro i
  let P := (atSite W i ×ˢ W) ∪ (insert 0 W ×ˢ atSite W i)
  have hs : atSite (pairs W) i ⊆ P.image (fun e => combine e.1 e.2) := by
    intro w hw
    obtain ⟨hw,hi⟩ := Finset.mem_filter.mp hw
    obtain ⟨⟨u,v⟩,h,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
    refine Finset.mem_image.mpr ⟨(u,v),?_,rfl⟩
    rcases Finset.mem_union.mp (support_product u v hi) with h₁|h₂
    · have h' : u ∈ W := by
        rcases Finset.mem_insert.mp hu with he|he
        · change u = 0 at he
          simp [he,support] at h₁
        · exact he
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h',h₁⟩,hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨hu, Finset.mem_filter.mpr ⟨hv,h₂⟩⟩)
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_product]
  calc
    _ ≤ r*(W.card+1)+(W.card+1)*r := Nat.add_le_add
      (Nat.mul_le_mul (hr i) (Nat.le_succ _)) (Nat.mul_le_mul (Finset.card_insert_le _ _) (hr i))
    _ = _ := by ring

end Qatlib.Papers.QImagTime19.MainResults.PauliGrouping
