/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-!
# Clique partitions with fixed block size

[BerzinaEtAl2004], Lemmas 1 and 3, pp. 144–145, use an independent set
to obstruct a partition into cliques. The argument works for arbitrary
simple graphs. For the red-green construction, a transversal of the
green pairs must itself be independent. The finite example checks why
the printed within-pair adjacency alone is insufficient.

* [Berzina et al., 2004](https://doi.org/10.1007/978-3-540-24618-3_11)
-/

namespace Qatlib.Papers.CliquePart04

variable {V : Type*}

/-- A partition into labelled cliques with exactly `q` vertices in every fibre. -/
def HasCliquePartition [Fintype V] (G : SimpleGraph V) (k q : ℕ) : Prop :=
  ∃ c : V → Fin k, (∀ x y, x ≠ y → c x = c y → G.Adj x y) ∧
    ∀ i, Nat.card {x // c x = i} = q

/-- The independent vertices must be sent to distinct clique labels. -/
theorem no_clique_partition_of_independent_embedding [Fintype V] (G : SimpleGraph V)
    {k q : ℕ} (v : Fin (k + 1) ↪ V)
    (hind : ∀ i j, i ≠ j → ¬ G.Adj (v i) (v j)) :
    ¬ HasCliquePartition G k q := by
  rintro ⟨c, hclique, -⟩
  have hinj : Function.Injective (c ∘ v) := by
    intro i j hij
    by_contra hne
    exact hind i j hne (hclique _ _ (fun h => hne (v.injective h)) hij)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

/-- Independent red vertices and a disjoint independent green transversal give the obstruction. -/
theorem no_clique_partition_of_red_green [Fintype V] (G : SimpleGraph V)
    {a b q : ℕ} (red : Fin (a + 2) ↪ V) (green : Fin b ↪ V)
    (hr : ∀ i j, i ≠ j → ¬ G.Adj (red i) (red j))
    (hg : ∀ i j, i ≠ j → ¬ G.Adj (green i) (green j))
    (hdisjoint : ∀ i j, red i ≠ green j)
    (hcross : ∀ i j, ¬ G.Adj (red i) (green j)) :
    ¬ HasCliquePartition G (a + b + 1) q := by
  rintro ⟨c, hclique, -⟩
  let label : Fin (a + 2) ⊕ Fin b → Fin (a + b + 1) :=
    Sum.elim (c ∘ red) (c ∘ green)
  have hinj : Function.Injective label := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        suffices i = j by cases this; rfl
        by_contra hne
        exact hr i j hne (hclique _ _ (fun h => hne (red.injective h)) hxy)
      | inr j => exact (hcross i j (hclique _ _ (hdisjoint i j) hxy)).elim
    | inr i =>
      cases y with
      | inl j => exact (hcross j i (hclique _ _ (hdisjoint j i) hxy.symm)).elim
      | inr j =>
        suffices i = j by cases this; rfl
        by_contra hne
        exact hg i j hne (hclique _ _ (fun h => hne (green.injective h)) hxy)
  have hcard := Fintype.card_le_of_injective label hinj
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- The first vertex in each of the first five blocks is red. -/
def counterRed (x : Fin 6 × Fin 4) : Prop := x.1.val < 5 ∧ x.2 = 0

/-- All four vertices in the last block are green. -/
def counterGreen (x : Fin 6 × Fin 4) : Prop := x.1 = 5

/-- The other vertices are black, with every possible incident edge present. -/
def counterBlack (x : Fin 6 × Fin 4) : Prop := ¬ counterRed x ∧ ¬ counterGreen x

/-- Green vertices form a clique, and there are no red-red or red-green edges. -/
def counterGraph : SimpleGraph (Fin 6 × Fin 4) where
  Adj x y := x ≠ y ∧ (counterBlack x ∨ counterBlack y ∨
    (counterGreen x ∧ counterGreen y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with hx | hy | ⟨hx, hy⟩
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hy
    · exact Or.inr (Or.inr ⟨hy, hx⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The six blocks are all four-vertex cliques, including the last green block. -/
theorem counter_graph_has_partition : HasCliquePartition counterGraph 6 4 := by
  refine ⟨Prod.fst, ?_, ?_⟩
  · intro x y hne heq
    refine ⟨hne, ?_⟩
    change x.1 = y.1 at heq
    by_cases hg : x.1 = 5
    · exact Or.inr (Or.inr ⟨hg, heq.symm.trans hg⟩)
    · have hyg : y.1 ≠ 5 := fun h => hg (heq.trans h)
      by_cases hr : counterRed x
      · refine Or.inr (Or.inl ⟨fun hyr => hne ?_, hyg⟩)
        exact Prod.ext heq (hr.2.trans hyr.2.symm)
      · exact Or.inl ⟨hr, hg⟩
  · intro i
    let fiberEquiv : {x : Fin 6 × Fin 4 // x.1 = i} ≃ Fin 4 :=
      { toFun := fun x => x.1.2
        invFun := fun j => ⟨(i, j), rfl⟩
        left_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr fiberEquiv, Nat.card_fin]

/-- The example has six blocks, five red vertices, and two adjacent green pairs. -/
theorem counter_graph_colours :
    (Nat.card {x // counterRed x} = 5) ∧
    (Nat.card {x // counterGreen x} = 4) ∧
    (∀ x y, counterRed x → (counterRed y ∨ counterGreen y) → ¬ counterGraph.Adj x y) ∧
    (∀ x y, x ≠ y → counterBlack x → counterGraph.Adj x y) ∧
    counterGraph.Adj (5, 0) (5, 1) ∧ counterGraph.Adj (5, 2) (5, 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr
      (show {x // counterRed x} ≃ Fin 5 from
        { toFun := fun x => ⟨x.1.1.val, x.2.1⟩
          invFun := fun i => ⟨(⟨i.val, by omega⟩, 0), i.isLt, rfl⟩
          left_inv := fun x => Subtype.ext (Prod.ext rfl x.2.2.symm)
          right_inv := fun _ => rfl }), Nat.card_fin]
  · rw [Nat.card_congr
      (show {x // counterGreen x} ≃ Fin 4 from
        { toFun := fun x => x.1.2
          invFun := fun i => ⟨(5, i), rfl⟩
          left_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl)
          right_inv := fun _ => rfl }), Nat.card_fin]
  · intro x y hx hy h
    have hxg : ¬ counterGreen x := fun e => by
      have hxlt := hx.1
      change x.1 = 5 at e
      rw [e] at hxlt
      contradiction
    rcases h.2 with hxb | hyb | hgg
    · exact hxb.1 hx
    · exact hy.elim hyb.1 hyb.2
    · exact hxg hgg.1
  · exact fun _ _ hne hx => ⟨hne, Or.inl hx⟩
  · exact ⟨by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

end Qatlib.Papers.CliquePart04
