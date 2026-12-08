/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.MainResults.LowerBounds.GadgetConnectivity
public import Qatlib.Papers.GraphConnect03.ParityReduce.ParityOrbitPeriod

@[expose] public section

/-!
# Parity embeddings for graph oracles

[DurrMhallaLei2003], Lemma 2 and Theorem 4. A directed two-track cycle gives both
a one-port list and an adjacency matrix. Adding a clique gives the hidden-port
list family on exactly `2 * p + k` vertices. The list promise is fixed outdegree.
The undirected matrix retains both directions of every successor edge. With
at least three columns an entry depends on at most one column.

Source: [Quantum query complexity of graph connectivity](https://arxiv.org/abs/quant-ph/0303169v3).
-/

set_option autoImplicit false

namespace Qatlib.Papers.GraphConnect03.RelationBound

open scoped BigOperators
open Qatlib.Papers.GraphConnect03.MainResults.LowerBounds
open Qatlib.Papers.GraphConnect03.ParityReduce

/-- A layered vertex consists of a column and a Boolean track. -/
abbrev LayerVertex (p : ℕ) := ZMod p × Bool

/-- One-port encoding of the parity successor, with the port made explicit. -/
def parityList {p : ℕ} (x : ZMod p → Bool) (v : LayerVertex p) (_ : Unit) :
    LayerVertex p :=
  (v.1 + 1, Bool.xor v.2 (x v.1))

/-- A directed adjacency-matrix entry tests whether the target is the unique successor. -/
def parityMatrix {p : ℕ} [NeZero p] (x : ZMod p → Bool)
    (q : LayerVertex p × LayerVertex p) : Bool :=
  decide (parityList x q.1 () = q.2)

/-- The one-port row is injective. -/
theorem parity_list_injective {p : ℕ} (x : ZMod p → Bool) (v : LayerVertex p) :
    Function.Injective (parityList x v) :=
  fun _ _ _ => Subsingleton.elim _ _

/-- The successor map is a permutation, so every target has exactly one predecessor. -/
theorem parity_list_bijective {p : ℕ} [NeZero p] (x : ZMod p → Bool) :
    Function.Bijective (fun v : LayerVertex p => parityList x v ()) :=
  (parityEquiv x).bijective

/-- If there are at least two columns, the successor always leaves its source vertex. -/
theorem parity_list_loopless {p : ℕ} (hp : 1 < p) (x : ZMod p → Bool) (v : LayerVertex p) :
    parityList x v () ≠ v := by
  let : Fact (1 < p) := ⟨hp⟩
  intro h
  have he : v.1 + 1 = v.1 + 0 := by simpa [parityList] using congrArg Prod.fst h
  exact one_ne_zero (add_left_cancel he)

/-- The parity list has exactly two vertices per column. -/
theorem parity_vertex_count (p : ℕ) [NeZero p] :
    Fintype.card (LayerVertex p) = 2 * p := by
  simp [LayerVertex, mul_comm]

/-- The directed matrix is strongly connected exactly when the input parity is odd. -/
theorem parity_matrix_strong_iff {p : ℕ} [NeZero p] (x : ZMod p → Bool) :
    (∀ u v, Relation.ReflTransGen (fun a b => parityMatrix x (a, b) = true) u v) ↔
      parityOf x = true := by
  have he : (fun a b => parityMatrix x (a, b) = true) = parityEdge x := by
    funext a b
    apply propext
    change decide (parityList x a () = b) = true ↔ parityList x a () = b
    exact decide_eq_true_iff
  rw [he]
  exact parity_edge_strong_iff x

/-- The one-port list induces the same strongly connected predicate as the successor matrix. -/
theorem parity_list_strong_iff {p : ℕ} [NeZero p] (x : ZMod p → Bool) :
    (∀ u v, Relation.ReflTransGen (fun a b => ∃ j, parityList x a j = b) u v) ↔
      parityOf x = true := by
  have he : (fun a b => ∃ j, parityList x a j = b) = parityEdge x := by
    funext a b
    apply propext
    constructor
    · rintro ⟨⟨⟩, h⟩
      exact h
    · exact fun h => ⟨(), h⟩
  rw [he]
  exact parity_edge_strong_iff x

/-- Replacing the bit in one column by its negation toggles global parity. -/
theorem parity_update_not {p : ℕ} [NeZero p] (x : ZMod p → Bool) (i : ZMod p) :
    parityOf (Function.update x i (!x i)) = !parityOf x := by
  have htotal (b : ZMod p → Bool) : bitZ (parityOf b) = ∑ j, bitZ (b j) := by
    rw [sum_bitZ]
    by_cases h : Odd (Finset.univ.filter (fun j => b j = true)).card
    · rw [ZMod.natCast_eq_one_iff_odd.mpr h]
      simp [parityOf, h, bitZ]
    · rw [ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp h)]
      simp [parityOf, h, bitZ]
  have hnot (b : Bool) : bitZ (!b) = bitZ b + 1 := by
    cases b <;> decide
  apply bitZ_injective
  rw [htotal, hnot, htotal, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => bitZ (x j)) (Finset.mem_univ i)]
  rw [Function.update_self]
  have hoff :
      ∑ j ∈ Finset.univ.erase i, bitZ (Function.update x i (!x i) j) =
        ∑ j ∈ Finset.univ.erase i, bitZ (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hoff, hnot]
  ac_rfl

/-- A list row observes only the bit in its own column. -/
theorem parity_list_eq_iff {p : ℕ} (x y : ZMod p → Bool) (v : LayerVertex p) :
    parityList x v () = parityList y v () ↔ x v.1 = y v.1 := by
  cases hv : v.2 <;> simp [parityList, hv]

/-- The matrix entry can change only if the source column's bit changes. -/
theorem parity_matrix_eq_of_bit_eq {p : ℕ} [NeZero p] (x y : ZMod p → Bool)
    (q : LayerVertex p × LayerVertex p) (h : x q.1.1 = y q.1.1) :
    parityMatrix x q = parityMatrix y q := by
  unfold parityMatrix
  rw [(parity_list_eq_iff x y q.1).2 h]

/-- The symmetric matrix of the underlying undirected parity graph. -/
def parityUndirectedMatrix {p : ℕ} [NeZero p] (x : ZMod p → Bool)
    (q : LayerVertex p × LayerVertex p) : Bool :=
  parityMatrix x q || parityMatrix x q.swap

/-- Reversing the two queried vertices leaves an undirected matrix entry unchanged. -/
theorem parity_undirected_matrix_symm {p : ℕ} [NeZero p] (x : ZMod p → Bool)
    (u v : LayerVertex p) :
    parityUndirectedMatrix x (u, v) = parityUndirectedMatrix x (v, u) :=
  Bool.or_comm _ _

/-- The underlying undirected parity graph is connected exactly for odd parity. -/
theorem parity_undirected_matrix_connected_iff {p : ℕ} [NeZero p] (x : ZMod p → Bool) :
    (∀ u v, Relation.ReflTransGen (fun a b => parityUndirectedMatrix x (a, b) = true) u v) ↔
      parityOf x = true := by
  have hforward {a b : LayerVertex p} (hab : parityEdge x a b) :
      parityUndirectedMatrix x (a, b) = true := by
    have hm : parityMatrix x (a, b) = true := decide_eq_true hab
    simp [parityUndirectedMatrix, hm]
  constructor
  · intro h
    apply (parity_edge_strong_iff x).1
    intro u v
    induction h u v with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      apply ih.trans
      have hab' : parityEdge x a b ∨ parityEdge x b a := by
        change (parityMatrix x (a, b) || parityMatrix x (b, a)) = true at hab
        rcases Bool.or_eq_true_iff.mp hab with h | h
        · have he : parityList x a () = b := of_decide_eq_true h
          exact Or.inl he
        · have he : parityList x b () = a := of_decide_eq_true h
          exact Or.inr he
      rcases hab' with hab' | hba
      · exact Relation.ReflTransGen.single hab'
      · have hstep : parityEquiv x b = a := hba
        have hperiod := parityEquiv_iterate_two_p x b
        rw [show 2 * p = (2 * p - 1) + 1 by have := NeZero.pos p; omega,
          Function.iterate_succ_apply, hstep] at hperiod
        change Relation.ReflTransGen (fun u v => parityStep x u = v) a b
        simpa only [parityEquiv_apply] using
          perm_reach_of_iterate (parityEquiv x) (2 * p - 1) a b hperiod
  · intro h u v
    induction (parity_edge_strong_iff x).2 h u v with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.tail (hforward hab)

/-- Choose the potential successor column for an unordered matrix coordinate. -/
def parityUndirectedColumn {p : ℕ} (q : LayerVertex p × LayerVertex p) : ZMod p :=
  if q.1.1 + 1 = q.2.1 then q.1.1 else q.2.1

/-- With at least three columns, a symmetric matrix entry depends only on the selected column. -/
theorem parity_undirected_matrix_eq_of_bit_eq {p : ℕ} [NeZero p] (hp : 2 < p)
    (x y : ZMod p → Bool) (q : LayerVertex p × LayerVertex p)
    (h : x (parityUndirectedColumn q) = y (parityUndirectedColumn q)) :
    parityUndirectedMatrix x q = parityUndirectedMatrix y q := by
  obtain ⟨a, b⟩ := q
  have zero (z : ZMod p → Bool) (u v : LayerVertex p) (hn : u.1 + 1 ≠ v.1) :
      parityMatrix z (u, v) = false := by
    simp [parityMatrix, parityList, Prod.ext_iff, hn]
  unfold parityUndirectedMatrix
  by_cases hf : a.1 + 1 = b.1
  · have hr : b.1 + 1 ≠ a.1 := by
      intro hr
      have hz : a.1 + (2 : ZMod p) = a.1 + 0 := by
        rw [← hf] at hr
        simpa [add_assoc, one_add_one_eq_two] using hr
      have htwo : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast add_left_cancel hz
      exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((ZMod.natCast_eq_zero_iff 2 p).1 htwo)
    simp only [parityUndirectedColumn, hf, ↓reduceIte] at h
    rw [parity_matrix_eq_of_bit_eq x y (a, b) h]
    simp [zero x b a hr, zero y b a hr]
  · simp only [parityUndirectedColumn, hf, ↓reduceIte] at h
    simp [zero x a b hf, zero y a b hf, parity_matrix_eq_of_bit_eq x y (b, a) h]

/-- The bit string obtained by changing exactly one column. -/
def flipColumn {p : ℕ} [NeZero p] (x : ZMod p → Bool) (i : ZMod p) : ZMod p → Bool :=
  Function.update x i (!x i)

/-- Flipping the same column twice restores the input. -/
theorem flip_column_involutive {p : ℕ} [NeZero p] (i : ZMod p) :
    Function.Involutive (fun x : ZMod p → Bool => flipColumn x i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp [flipColumn]
  · simp [flipColumn, Function.update_of_ne h]

/-- The adversary neighbours of a bit string are its distinct single-column flips. -/
noncomputable def parityNeighbors {p : ℕ} [NeZero p] (x : ZMod p → Bool) :
    Finset (ZMod p → Bool) := by
  classical
  exact Finset.univ.image (flipColumn x)

/-- Distinct flipped columns give distinct strings, so the relation has degree `p`. -/
theorem parity_degree {p : ℕ} [NeZero p] (x : ZMod p → Bool) :
    (parityNeighbors x).card = p := by
  classical
  rw [parityNeighbors, Finset.card_image_of_injective]
  · simp
  · intro i j h
    by_contra hij
    have he := congrFun h i
    simp only [flipColumn, Function.update_self, Function.update_of_ne hij] at he
    cases hi : x i <;> simp [hi] at he

/-- The single-column-flip relation is symmetric. -/
theorem parity_neighbors_symm {p : ℕ} [NeZero p] (x y : ZMod p → Bool) :
    y ∈ parityNeighbors x ↔ x ∈ parityNeighbors y := by
  have reverse (a b : ZMod p → Bool) (h : b ∈ parityNeighbors a) :
      a ∈ parityNeighbors b := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, flip_column_involutive i a⟩
  exact ⟨reverse x y, reverse y x⟩

/-- A single-column relation edge has opposite connectivity labels. -/
theorem parity_neighbors_opposite {p : ℕ} [NeZero p] {x y : ZMod p → Bool}
    (h : y ∈ parityNeighbors x) : parityOf x ≠ parityOf y := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  rw [flipColumn, parity_update_not]
  cases parityOf x <;> decide

/-- Any oracle entry determined by one column has changed-coordinate load at most one. -/
theorem parity_load_le_one {p : ℕ} [NeZero p] {A : Type} [DecidableEq A]
    (entry : (ZMod p → Bool) → A) (x : ZMod p → Bool) (i : ZMod p)
    (hlocal : ∀ y, x i = y i → entry x = entry y) :
    ((parityNeighbors x).filter fun y => entry x ≠ entry y).card ≤ 1 := by
  classical
  rw [← Finset.card_singleton (flipColumn x i)]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
  by_cases hij : i = j
  · simp [hij]
  · exact (hc (hlocal _ (Function.update_of_ne hij ..).symm)).elim

/-- A hidden-port input stores one crossing bit and two forward ports in each column. -/
abbrev HiddenPortInput (p k : ℕ) := ZMod p → Bool × (Bool → ZMod k)

/-- A vertex is either a layered vertex or a vertex of the auxiliary clique. -/
abbrev HiddenPortVertex (p k : ℕ) := LayerVertex p ⊕ ZMod k

/-- The actual ordered list entry, including the clique rows. -/
noncomputable def hiddenPortList {p k : ℕ} (x : HiddenPortInput p k)
    (q : HiddenPortVertex p k × ZMod k) : HiddenPortVertex p k :=
  gadgetNbr (fun i => (x i).1) (fun i => (x i).2) q.1 q.2

/-- Each row has exactly `k` distinct destinations. -/
theorem hidden_port_list_injective {p k : ℕ} [NeZero k] (x : HiddenPortInput p k)
    (v : HiddenPortVertex p k) : Function.Injective (fun j => hiddenPortList x (v, j)) :=
  gadgetNbr_injective _ _ v

/-- With at least two columns, every list entry points away from its own source vertex. -/
theorem hidden_port_list_loopless {p k : ℕ} (hp : 1 < p) (x : HiddenPortInput p k)
    (v : HiddenPortVertex p k) (j : ZMod k) : hiddenPortList x (v, j) ≠ v := by
  classical
  cases v with
  | inl v =>
    by_cases h : j = (x v.1).2 v.2
    · simpa [hiddenPortList, gadgetNbr, h, parityList] using
        parity_list_loopless hp (fun i => (x i).1) v
    · simp [hiddenPortList, gadgetNbr, h]
  | inr v =>
    by_cases h : j = 0
    · simp [hiddenPortList, gadgetNbr, h]
    · simp [hiddenPortList, gadgetNbr, h]

/-- The two tracks and the auxiliary clique give the exact vertex budget. -/
theorem hidden_port_vertex_count (p k : ℕ) [NeZero p] [NeZero k] :
    Fintype.card (HiddenPortVertex p k) = 2 * p + k := by
  simp [HiddenPortVertex, mul_comm]

/-- Strong connectivity of the graph read from the list is exactly odd parity. -/
theorem hidden_port_strong_iff {p k : ℕ} [NeZero p] [NeZero k]
    (x : HiddenPortInput p k) (hk : 1 < k) :
    (∀ u v, Relation.ReflTransGen (fun a b => ∃ j, hiddenPortList x (a, j) = b) u v) ↔
      parityOf (fun i => (x i).1) = true :=
  gadget_strong_iff (fun i => (x i).2) hk

/-- Clique rows are independent of the hidden-port input. -/
theorem hidden_port_list_clique {p k : ℕ} (x y : HiddenPortInput p k) (v j : ZMod k) :
    hiddenPortList x (Sum.inr v, j) = hiddenPortList y (Sum.inr v, j) := rfl

/-- A layered row agrees when the column data agree or neither input uses this port for the
forward successor. -/
theorem hidden_port_list_eq_of_local {p k : ℕ} (x y : HiddenPortInput p k)
    (i : ZMod p) (b : Bool) (j : ZMod k)
    (h : x i = y i ∨ (j ≠ (x i).2 b ∧ j ≠ (y i).2 b)) :
    hiddenPortList x (Sum.inl (i, b), j) = hiddenPortList y (Sum.inl (i, b), j) := by
  rcases h with h | ⟨hx, hy⟩
  · simp [hiddenPortList, gadgetNbr, h]
  · simp [hiddenPortList, gadgetNbr, hx, hy]

/-- The list oracle determines the entire hidden-port input. The port leading to the next
layer identifies each forward port, and its target track recovers the crossing bit. -/
theorem hidden_port_oracle_injective {p k : ℕ} :
    Function.Injective (hiddenPortList : HiddenPortInput p k →
      (HiddenPortVertex p k × ZMod k) → HiddenPortVertex p k) := by
  intro x y h
  have hp (i : ZMod p) (b : Bool) : (x i).2 b = (y i).2 b := by
    have he := congrFun h (Sum.inl (i, b), (x i).2 b)
    by_contra hn
    simp [hiddenPortList, gadgetNbr, hn] at he
  funext i
  refine Prod.ext ?_ (funext (hp i))
  have he := congrFun h (Sum.inl (i, false), (x i).2 false)
  simpa [hiddenPortList, gadgetNbr, hp i false] using he

end Qatlib.Papers.GraphConnect03.RelationBound
