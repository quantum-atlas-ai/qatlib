/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.MainResults.LowerBounds.Theorem5MatrixConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Changed-coordinate loads for the matrix edge switch

A removed edge leaves at most two oriented choices per vertex for the other removed edge.
An inserted edge fixes its endpoints and leaves at most two old neighbors at each endpoint.
On a changed coordinate of a related pair the two directions therefore have load product
at most `8n`. This gives the denominator bound for [DurrMhallaLei2003], Theorem 5.
-/

@[expose] public section

namespace Qatlib.Papers.GraphConnect03.MatrixLower

open scoped Classical
open Qatlib.Papers.GraphConnect03.MainResults.Model
open Qatlib.Papers.GraphConnect03.MainResults.LowerBounds

/-- An unordered edge viewed as a predicate on an ordered adjacency-matrix coordinate. -/
private abbrev sameEdge {n : ℕ} (a b i j : Vertex n) : Prop :=
  (i = a ∧ j = b) ∨ (i = b ∧ j = a)

/-- Adjacency table that removes `ab, cd` and inserts `ac, bd`. -/
private noncomputable def switched {n : ℕ} (M : UndirectedMatrix n) (a b c d : Vertex n) :
    Vertex n → Vertex n → Bool :=
  fun i j => if sameEdge a b i j ∨ sameEdge c d i j then false
    else if sameEdge a c i j ∨ sameEdge b d i j then true else M.adj i j

/-- Swapping the two removed edges leaves the switched table unchanged. -/
private theorem swapped_edges {n : ℕ} (M : UndirectedMatrix n) (a b c d : Vertex n) :
    switched M a b c d = switched M c d a b := by
  funext i j
  simp [switched, sameEdge, or_comm, or_left_comm]

/-- Reversing both removed edges leaves the switched table unchanged. -/
private theorem reversed_edges {n : ℕ} (M : UndirectedMatrix n) (a b c d : Vertex n) :
    switched M a b c d = switched M b a d c := by
  funext i j
  simp [switched, sameEdge, or_comm, or_left_comm]

/-- Every related adjacency table is obtained by deleting and inserting the four
edges named in the source relation. -/
private theorem switched_of_relation {n : ℕ} {M M' : UndirectedMatrix n}
    (h : MatrixEdgeSwapRel M M') :
    ∃ a b c d, M.adj a b = true ∧ M.adj c d = true ∧ M'.adj = switched M a b c d := by
  obtain ⟨a, b, c, d, _, _, _, _, _, _, habM, hcdM, habM', hcdM',
    hacM', hbdM', _, _, hagree⟩ := h
  have heq : M'.adj = switched M a b c d := by
    funext i j
    unfold switched
    split_ifs with hremove hinsert
    · rcases hremove with (⟨hi, hj⟩ | ⟨hi, hj⟩) | (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · rw [hi, hj]; exact habM'
      · rw [hi, hj]; exact (M'.symm b a).trans habM'
      · rw [hi, hj]; exact hcdM'
      · rw [hi, hj]; exact (M'.symm d c).trans hcdM'
    · rcases hinsert with (⟨hi, hj⟩ | ⟨hi, hj⟩) | (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · rw [hi, hj]; exact hacM'
      · rw [hi, hj]; exact (M'.symm c a).trans hacM'
      · rw [hi, hj]; exact hbdM'
      · rw [hi, hj]; exact (M'.symm d b).trans hbdM'
    · apply hagree
      intro h
      rcases h with h | h | h | h | h | h | h | h
      · exact hremove (Or.inl (Or.inl h))
      · exact hremove (Or.inl (Or.inr h))
      · exact hremove (Or.inr (Or.inl h))
      · exact hremove (Or.inr (Or.inr h))
      · exact hinsert (Or.inl (Or.inl h))
      · exact hinsert (Or.inl (Or.inr h))
      · exact hinsert (Or.inr (Or.inl h))
      · exact hinsert (Or.inr (Or.inr h))
  exact ⟨a, b, c, d, habM, hcdM, heq⟩

/-- An existing edge deleted by a switch determines one of the removed edges. -/
private theorem removed_edge_parameters {n : ℕ} {M M' : UndirectedMatrix n}
    (h : MatrixEdgeSwapRel M M') {u v : Vertex n}
    (huv : M.adj u v = true) (huv' : M'.adj u v = false) :
    ∃ c d, M.adj c d = true ∧ M'.adj = switched M u v c d := by
  obtain ⟨a, b, c, d, habM, hcdM, heq⟩ := switched_of_relation h
  have hremove : sameEdge a b u v ∨ sameEdge c d u v := by
    by_contra hn
    have hz := congrFun (congrFun heq u) v
    simp [switched, hn, huv, huv'] at hz
  rcases hremove with (⟨hi, hj⟩ | ⟨hi, hj⟩) | (⟨hi, hj⟩ | ⟨hi, hj⟩)
  · rw [hi, hj]; exact ⟨c, d, hcdM, heq⟩
  · rw [hi, hj]; exact ⟨d, c, (M.symm d c).trans hcdM, heq.trans (reversed_edges M a b c d)⟩
  · rw [hi, hj]; exact ⟨a, b, habM, heq.trans (swapped_edges M a b c d)⟩
  · rw [hi, hj]; exact ⟨b, a, (M.symm b a).trans habM, (heq.trans (swapped_edges M a b c d)).trans
      (reversed_edges M c d a b)⟩

/-- A newly inserted edge fixes one old edge incident to each of its endpoints. -/
private theorem inserted_edge_parameters {n : ℕ} {M M' : UndirectedMatrix n}
    (h : MatrixEdgeSwapRel M M') {u v : Vertex n}
    (huv : M.adj u v = false) (huv' : M'.adj u v = true) :
    ∃ b d, M.adj u b = true ∧ M.adj v d = true ∧ M'.adj = switched M u b v d := by
  obtain ⟨a, b, c, d, habM, hcdM, heq⟩ := switched_of_relation h
  have hinsert : sameEdge a c u v ∨ sameEdge b d u v := by
    by_contra hn
    have hz := congrFun (congrFun heq u) v
    simp [switched, hn, huv, huv'] at hz
  rcases hinsert with (⟨hi, hj⟩ | ⟨hi, hj⟩) | (⟨hi, hj⟩ | ⟨hi, hj⟩)
  · rw [hi, hj]; exact ⟨b, d, habM, hcdM, heq⟩
  · rw [hi, hj]; exact ⟨d, b, hcdM, habM, heq.trans (swapped_edges M a b c d)⟩
  · rw [hi, hj]; exact ⟨a, c, (M.symm b a).trans habM, (M.symm d c).trans hcdM,
      heq.trans (reversed_edges M a b c d)⟩
  · rw [hi, hj]; exact ⟨c, a, (M.symm d c).trans hcdM, (M.symm b a).trans habM,
      (heq.trans (reversed_edges M a b c d)).trans (swapped_edges M b a d c)⟩

/-- Count the related matrices in a family whose entry at a specified coordinate is changed. -/
noncomputable def matrixSwitchLoad {n : ℕ} (M : UndirectedMatrix n)
    (family : Finset (UndirectedMatrix n)) (u v : Vertex n) : ℕ :=
  (family.filter fun M' => MatrixEdgeSwapRel M M' ∧ M.adj u v ≠ M'.adj u v).card

/-- A removed matrix entry leaves at most `2n` possible edge switches. -/
theorem matrix_switch_removed_load_le {n : ℕ} (M : UndirectedMatrix n) (hM : TwoRegular M)
    (family : Finset (UndirectedMatrix n)) (u v : Vertex n) (huv : M.adj u v = true) :
    matrixSwitchLoad M family u v ≤ 2 * n := by
  classical
  let E := (Finset.univ : Finset (Vertex n)).sigma
    (fun c => Finset.univ.filter (fun d : Vertex n => M.adj c d = true))
  let f (p : Σ _c : Vertex n, Vertex n) := switched M u v p.1 p.2
  have hmap : Set.MapsTo (@UndirectedMatrix.adj n)
      ↑(family.filter fun M' => MatrixEdgeSwapRel M M' ∧ M.adj u v ≠ M'.adj u v)
      (E.image f : Set (Vertex n → Vertex n → Bool)) := by
    intro M' h
    obtain ⟨_, hrel, hne⟩ := Finset.mem_filter.mp h
    have hfalse : M'.adj u v = false := by
      cases he : M'.adj u v <;> simp_all
    obtain ⟨c, d, hd, he⟩ := removed_edge_parameters hrel huv hfalse
    exact Finset.mem_image.mpr ⟨⟨c, d⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, he.symm⟩
  have hi : Function.Injective (@UndirectedMatrix.adj n) := by
    intro a b h
    cases a
    cases b
    cases h
    rfl
  calc
    _ ≤ (E.image f).card := Finset.card_le_card_of_injOn _ hmap hi.injOn
    _ ≤ E.card := Finset.card_image_le
    _ = 2 * n := by
      have hd (c : Vertex n) : (Finset.univ.filter (fun d => M.adj c d = true)).card = 2 :=
        hM c
      simp [E, Finset.card_sigma, hd, Vertex, Nat.mul_comm]

/-- An inserted matrix entry leaves at most four possible pairs of incident old edges. -/
theorem matrix_switch_inserted_load_le {n : ℕ} (M : UndirectedMatrix n) (hM : TwoRegular M)
    (family : Finset (UndirectedMatrix n)) (u v : Vertex n) (huv : M.adj u v = false) :
    matrixSwitchLoad M family u v ≤ 4 := by
  classical
  let E := (Finset.univ.filter (fun b : Vertex n => M.adj u b = true)).product
    (Finset.univ.filter (fun d : Vertex n => M.adj v d = true))
  let f (p : Vertex n × Vertex n) := switched M u p.1 v p.2
  have hmap : Set.MapsTo (@UndirectedMatrix.adj n)
      ↑(family.filter fun M' => MatrixEdgeSwapRel M M' ∧ M.adj u v ≠ M'.adj u v)
      (E.image f : Set (Vertex n → Vertex n → Bool)) := by
    intro M' h
    obtain ⟨_, hrel, hne⟩ := Finset.mem_filter.mp h
    have htrue : M'.adj u v = true := by
      cases he : M'.adj u v <;> simp_all
    obtain ⟨b, d, hb, hd, he⟩ := inserted_edge_parameters hrel huv htrue
    have hbd : (b, d) ∈ E := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
    exact Finset.mem_image.mpr ⟨(b, d), hbd, he.symm⟩
  have hi : Function.Injective (@UndirectedMatrix.adj n) := by
    intro a b h
    cases a
    cases b
    cases h
    rfl
  calc
    _ ≤ (E.image f).card := Finset.card_le_card_of_injOn _ hmap hi.injOn
    _ ≤ E.card := Finset.card_image_le
    _ = 4 := by
      have hd (c : Vertex n) : (Finset.univ.filter (fun d => M.adj c d = true)).card = 2 :=
        hM c
      simp [E, Finset.card_product, hd]

/-- The source adversary load product is at most `8n` on every changed coordinate of
two 2-regular matrices, including across the single-cycle and balanced two-cycle promises. -/
theorem matrix_switch_changed_load_product_le {n : ℕ} (M M' : UndirectedMatrix n)
    (hM : TwoRegular M) (hM' : TwoRegular M') (X Y : Finset (UndirectedMatrix n))
    (u v : Vertex n) (hne : M.adj u v ≠ M'.adj u v) :
    matrixSwitchLoad M Y u v * matrixSwitchLoad M' X u v ≤ 8 * n := by
  cases hx : M.adj u v <;> cases hy : M'.adj u v
  · exact (hne (hx.trans hy.symm)).elim
  · calc
      _ ≤ 4 * (2 * n) := Nat.mul_le_mul (matrix_switch_inserted_load_le M hM Y u v hx)
        (matrix_switch_removed_load_le M' hM' X u v hy)
      _ = _ := by omega
  · calc
      _ ≤ (2 * n) * 4 := Nat.mul_le_mul (matrix_switch_removed_load_le M hM Y u v hx)
        (matrix_switch_inserted_load_le M' hM' X u v hy)
      _ = _ := by omega
  · exact (hne (hx.trans hy.symm)).elim

end Qatlib.Papers.GraphConnect03.MatrixLower
