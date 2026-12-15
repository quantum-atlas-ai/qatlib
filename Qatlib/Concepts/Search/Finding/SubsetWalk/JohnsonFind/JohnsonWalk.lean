/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.TwoLevelLower

@[expose] public section

/-!
# The Johnson transition kernel in the balanced range

The Johnson kernel `johnsonKernel (Fin n) r` is the normalized transition matrix of the
Johnson graph on `r`-element subsets of an `n`-element ground set: two vertices are adjacent
when their subsets share `r - 1` elements, and each row is uniform over the `r * (n - r)`
neighbors. This module counts the neighbors of a vertex to prove that the kernel is a
transition matrix in the balanced range `2 * r ≤ n`.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Concepts.SubsetWalk.JohnsonFind

open Qatlib.Concepts.WalkSearch.TwoLevelLower
open scoped BigOperators

/-- A basis label of the Johnson graph on a population of size `n`. -/
abbrev Vertex (n r : ℕ) := {s : Finset (Fin n) // s.card = r}

/-- The Johnson transition kernel, uniform over the `r * (n - r)` neighbors of each vertex. -/
noncomputable def johnsonKernel {n r : ℕ} : Vertex n r → Vertex n r → ℝ :=
  fun s t => if (s.1 ∩ t.1).card = r - 1 then ((r * (n - r) : ℕ) : ℝ)⁻¹ else 0

/-- The Johnson kernel is symmetric. -/
theorem johnsonKernel_symm {n r : ℕ} (s t : Vertex n r) :
    johnsonKernel s t = johnsonKernel t s := by
  unfold johnsonKernel
  congr 1
  rw [Finset.inter_comm]

/-- The Johnson kernel is nonnegative in the balanced range. -/
theorem johnsonKernel_nonneg {n r : ℕ} (hr : 0 < r) (h2r : 2 * r ≤ n)
    (s t : Vertex n r) : 0 ≤ johnsonKernel s t := by
  unfold johnsonKernel
  split
  · refine le_of_lt (inv_pos.mpr ?_)
    have hsub : 1 ≤ n - r := by omega
    have hpos : 0 < (r * (n - r) : ℕ) := Nat.mul_pos hr (by omega)
    exact_mod_cast hpos
  · exact le_rfl

/-- Two Johnson vertices are adjacent when their subsets differ by exactly one element. -/
def johnsonAdj {n r : ℕ} (a b : Vertex n r) : Prop := (a.1 \ b.1).card = 1

instance {n r : ℕ} (a b : Vertex n r) : Decidable (johnsonAdj a b) :=
  inferInstanceAs (Decidable ((a.1 \ b.1).card = 1))

/-- Adjacency of Johnson vertices is symmetric. -/
theorem johnsonAdj_symm {n r : ℕ} {a b : Vertex n r} (h : johnsonAdj a b) : johnsonAdj b a := by
  have h1 : (a.1 \ b.1).card + (a.1 ∩ b.1).card = a.1.card := Finset.card_sdiff_add_card_inter _ _
  have h2 : (b.1 \ a.1).card + (b.1 ∩ a.1).card = b.1.card := Finset.card_sdiff_add_card_inter _ _
  rw [Finset.inter_comm] at h2
  have ha : a.1.card = r := a.2
  have hb : b.1.card = r := b.2
  have h3 : (b.1 \ a.1).card = (a.1 \ b.1).card := by omega
  show (b.1 \ a.1).card = 1
  exact h3.trans h

/-- Swapping the element `a` of a subset for an outside element `b` gives another subset of the
same cardinality. -/
def swapVertex {n r : ℕ} (s : Vertex n r) (a b : Fin n) (ha : a ∈ s.1) (hb : b ∉ s.1) :
    Vertex n r :=
  ⟨(s.1 \ {a}) ∪ {b}, by
    have hdis : Disjoint (s.1 \ {a}) {b} := by
      rw [Finset.disjoint_singleton_right]
      exact fun h => hb (Finset.mem_sdiff.mp h).1
    have h : (s.1 \ {a}).card + (s.1 ∩ {a}).card = s.1.card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_singleton_of_mem ha, Finset.card_singleton, s.2] at h
    rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton]
    omega⟩

/-- The swapped vertex drops `a` and gains `b`. -/
theorem swapVertex_val {n r : ℕ} (s : Vertex n r) (a b : Fin n) (ha : a ∈ s.1) (hb : b ∉ s.1) :
    (swapVertex s a b ha hb).1 = (s.1 \ {a}) ∪ {b} := rfl

/-- The number of `r`-element subsets meeting a fixed `r`-element subset in exactly `r - 1`
elements is `r * (n - r)`: each such subset drops one of the `r` elements of the fixed subset
and adds one of the `n - r` remaining elements. -/
theorem neighbor_card {n r : ℕ} (hr : 0 < r) (s : Vertex n r) :
    (Finset.univ.filter fun t : Vertex n r => (s.1 ∩ t.1).card = r - 1).card = r * (n - r) := by
  classical
  have hrs : s.1.card = r := s.2
  let swapFn : ↥(s.1 ×ˢ (Finset.univ \ s.1)) → Vertex n r :=
    fun ⟨(a, b), hab⟩ => swapVertex s a b
      (Finset.mem_product.mp hab).1
      (Finset.mem_sdiff.mp (Finset.mem_product.mp hab).2).2
  have hN : (Finset.univ.filter fun t : Vertex n r => (s.1 ∩ t.1).card = r - 1) =
      (s.1 ×ˢ (Finset.univ \ s.1)).attach.image swapFn := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
    constructor
    · intro ht
      have ht2 : t.1.card = r := t.2
      have h1 : (s.1 \ t.1).card = 1 := by
        have h := Finset.card_sdiff_add_card_inter s.1 t.1
        have hinter : (s.1 ∩ t.1).card = r - 1 := ht
        have hscard : s.1.card = r := hrs
        omega
      have h2 : (t.1 \ s.1).card = 1 := by
        have h := Finset.card_sdiff_add_card_inter t.1 s.1
        rw [Finset.inter_comm] at h
        have hinter : (t.1 ∩ s.1).card = r - 1 := by rw [Finset.inter_comm]; exact ht
        have htcard : t.1.card = r := ht2
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h2
      have ha' : a ∈ s.1 \ t.1 := ha.symm ▸ Finset.mem_singleton_self a
      have has : a ∈ s.1 := (Finset.mem_sdiff.mp ha').1
      have hat : a ∉ t.1 := (Finset.mem_sdiff.mp ha').2
      have hb' : b ∈ t.1 \ s.1 := hb.symm ▸ Finset.mem_singleton_self b
      have hbt : b ∈ t.1 := (Finset.mem_sdiff.mp hb').1
      have hbs : b ∉ s.1 := (Finset.mem_sdiff.mp hb').2
      refine ⟨⟨(a, b), Finset.mem_product.mpr ⟨has, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ b, hbs⟩⟩⟩, ?_⟩
      apply Subtype.ext
      show (s.1 \ {a}) ∪ {b} = t.1
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (⟨hxs, hxa⟩ | rfl)
        · by_cases hxt : x ∈ t.1
          · exact hxt
          · exact absurd (Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hxs, hxt⟩)) hxa
        · exact hbt
      · intro hxt
        by_cases hxs : x ∈ s.1
        · refine Or.inl ⟨hxs, ?_⟩
          intro hxa
          subst hxa
          exact hat hxt
        · exact Or.inr (Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr ⟨hxt, hxs⟩))
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨a, b⟩, hab⟩ := x
      have has : a ∈ s.1 := (Finset.mem_product.mp hab).1
      have hbs : b ∉ s.1 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hab).2).2
      show (s.1 ∩ ((s.1 \ {a}) ∪ {b})).card = r - 1
      have hinter : s.1 ∩ ((s.1 \ {a}) ∪ {b}) = s.1 \ {a} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hxs, hx | rfl⟩
          · exact hx
          · exact absurd hxs hbs
        · rintro ⟨hxs, hxa⟩
          exact ⟨hxs, Or.inl ⟨hxs, hxa⟩⟩
      rw [hinter]
      have h := Finset.card_sdiff_add_card_inter s.1 {a}
      rw [Finset.inter_singleton_of_mem has, Finset.card_singleton, hrs] at h
      omega
  have hinj : Set.InjOn
      swapFn (↑((s.1 ×ˢ (Finset.univ \ s.1)).attach) : Set ↥(s.1 ×ˢ (Finset.univ \ s.1))) := by
    intro x hx y hy hxy
    obtain ⟨⟨a, b⟩, hab⟩ := x
    obtain ⟨⟨a', b'⟩, hab'⟩ := y
    have hx1 : a ∈ s.1 := (Finset.mem_product.mp hab).1
    have hx2 : b ∉ s.1 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hab).2).2
    have hy1 : a' ∈ s.1 := (Finset.mem_product.mp hab').1
    have hy2 : b' ∉ s.1 := (Finset.mem_sdiff.mp (Finset.mem_product.mp hab').2).2
    have hval : (s.1 \ {a}) ∪ {b} = (s.1 \ {a'}) ∪ {b'} := by
      have h := congrArg Subtype.val hxy
      exact h
    have hxa : a = a' := by
      by_cases h : a = a'
      · exact h
      · exfalso
        have hmem : a ∈ (s.1 \ {a}) ∪ {b} := by
          rw [hval]
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
          exact Or.inl ⟨hx1, h⟩
        have hnot : a ∉ (s.1 \ {a}) ∪ {b} := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h | h
          · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self a)
          · exact hx2 (Finset.mem_singleton.mp h ▸ hx1)
        exact hnot hmem
    have hxb : b = b' := by
      have hmem : b ∈ (s.1 \ {a}) ∪ {b} := by
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self b))
      rw [hval] at hmem
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hmem
      rcases hmem with ⟨hxs, _⟩ | heq
      · exact absurd hxs hx2
      · exact heq
    exact Subtype.ext (Prod.ext hxa hxb)
  rw [hN, Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_product,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hrs]

/-- In the balanced range every row of the Johnson kernel sums to one. -/
theorem johnsonKernel_row_sum {n r : ℕ} (hr : 0 < r) (h2r : 2 * r ≤ n)
    (s : Vertex n r) : ∑ t, johnsonKernel s t = 1 := by
  classical
  have hrn : r ≤ n := by omega
  have hpos : 0 < r * (n - r) := by
    have h : 0 < n - r := by omega
    exact Nat.mul_pos hr h
  have hfilter : ∑ t, johnsonKernel s t =
      ∑ t ∈ Finset.univ.filter (fun t : Vertex n r => (s.1 ∩ t.1).card = r - 1),
        ((r * (n - r) : ℕ) : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    unfold johnsonKernel
    split <;> simp_all
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, neighbor_card hr s]
  have hcast : ((r * (n - r) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact mul_inv_cancel₀ hcast

/-- The Johnson kernel is a transition matrix in the balanced range. -/
theorem johnsonKernel_isTransitionMatrix {n r : ℕ} (hr : 0 < r) (h2r : 2 * r ≤ n) :
    IsTransitionMatrix (johnsonKernel (n := n) (r := r)) :=
  ⟨johnsonKernel_nonneg hr h2r,
    johnsonKernel_row_sum hr h2r⟩

end Qatlib.Concepts.SubsetWalk.JohnsonFind
