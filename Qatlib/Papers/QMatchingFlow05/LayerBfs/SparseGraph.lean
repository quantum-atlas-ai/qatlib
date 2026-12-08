/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A sparse directed graph that reads one marked slot in each row

In the hole-permitting list model of [AmbainisSpalek2006], §§2–3, the
input to each gadget row is a unique hidden slot and its Boolean color.
The color changes one endpoint, while the list length and the number of
live neighbors stay fixed. Distances from the root recover all colors.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs.SparseGraph

/-- The graph has a root, two auxiliary vertices, and two vertices for each row. -/
inductive Vertex (k : ℕ)
  | root : Vertex k
  | first : Vertex k
  | second : Vertex k
  | row : Fin k → Vertex k
  | target : Fin k → Vertex k
  deriving DecidableEq

open Vertex

/-- The three common vertices and two copies of each row index enumerate the vertex set. -/
def vertexEquiv (k : ℕ) : Vertex k ≃ Fin 3 ⊕ (Fin k ⊕ Fin k) where
  toFun
    | .root => .inl 0
    | .first => .inl 1
    | .second => .inl 2
    | .row i => .inr (.inl i)
    | .target i => .inr (.inr i)
  invFun
    | .inl j => if j = 0 then .root else if j = 1 then .first else .second
    | .inr (.inl i) => .row i
    | .inr (.inr i) => .target i
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with j | (i | i)
    · fin_cases j <;> rfl
    · rfl
    · rfl

/-- The graph's vertex type is finite. -/
instance (k : ℕ) : Fintype (Vertex k) := Fintype.ofEquiv _ (vertexEquiv k).symm

/-- The graph uses exactly two vertices per test row and three shared vertices. -/
theorem card_vertex (k : ℕ) : Fintype.card (Vertex k) = 2 * k + 3 := by
  rw [Fintype.card_congr (vertexEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Each row chooses one hidden slot and the Boolean color of that slot. -/
abbrev Input (k L : ℕ) := Fin k → Fin L × Bool

/-- The input bit at a row, slot, and color address. Exactly one bit per row is true. -/
def inputBit {k L : ℕ} (X : Input k L) (i : Fin k) (j : Fin L) (flag : Bool) : Bool :=
  decide (X i = (j, flag))

/-- The marked input bit is unique in every row. -/
theorem input_bit_unique {k L : ℕ} (X : Input k L) (i : Fin k) :
    ∃! key : Fin L × Bool, inputBit X i key.1 key.2 = true := by
  refine ⟨X i, ?_, ?_⟩
  · simp [inputBit]
  · intro key hk
    have he : X i = key := by simpa [inputBit] using hk
    exact he.symm

/-- The hidden arc points to the row's target on a positive bit and to a common auxiliary
vertex on a negative bit. -/
def hiddenNeighbor {k : ℕ} (i : Fin k) (flag : Bool) : Vertex k :=
  if flag then target i else first

/-- The intended directed adjacency relation. The auxiliary chain reaches every target in
three steps, and only the input row can give that target a two-step path. -/
def Adj {k L : ℕ} (X : Input k L) : Vertex k → Vertex k → Prop
  | .root, v => v = first ∨ ∃ i, v = row i
  | .first, v => v = root ∨ v = second
  | .second, v => v = root ∨ ∃ i, v = target i
  | .row i, v => v = root ∨ v = hiddenNeighbor i (X i).2
  | .target _, v => v = root

/-- The corresponding finite sets of distinct outgoing neighbors. -/
def neighbors {k L : ℕ} (X : Input k L) : Vertex k → Finset (Vertex k)
  | .root => insert first (Finset.univ.map ⟨row, fun _ _ h => Vertex.row.inj h⟩)
  | .first => {root, second}
  | .second => insert root (Finset.univ.map ⟨target, fun _ _ h => Vertex.target.inj h⟩)
  | .row i => {root, hiddenNeighbor i (X i).2}
  | .target _ => {root}

/-- The outgoing-neighbor sets are exactly the adjacency relation. -/
theorem mem_neighbors {k L : ℕ} (X : Input k L) (u v : Vertex k) :
    v ∈ neighbors X u ↔ Adj X u v := by
  cases u <;> simp [neighbors, Adj, Finset.mem_map, eq_comm]
  all_goals rfl

/-- Out-degree is fixed for each row, independently of the input colors and positions. -/
theorem neighbor_counts {k L : ℕ} (X : Input k L) (u : Vertex k) :
    (neighbors X u).card = match u with
      | .root => k + 1
      | .first => 2
      | .second => k + 1
      | .row _ => 2
      | .target _ => 1 := by
  cases u with
  | root =>
    rw [neighbors, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
    simp
  | first => simp [neighbors]
  | second =>
    rw [neighbors, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
    simp
  | row i =>
    have hn : (root : Vertex k) ≠ hiddenNeighbor i (X i).2 := by
      cases (X i).2 <;> simp [hiddenNeighbor]
    simp [neighbors, Finset.card_pair hn]
  | target _ => simp [neighbors]

/-- An arc has one origin and one member in its finite outgoing-neighbor set. -/
abbrev Arc {k L : ℕ} (X : Input k L) := Σ u : Vertex k, ↥(neighbors X u)

/-- There are exactly five live arcs per row and four shared arcs. -/
theorem card_arc {k L : ℕ} (X : Input k L) : Fintype.card (Arc X) = 5 * k + 4 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, neighbor_counts]
  let d (v : Vertex k) := match v with
    | .root => k + 1
    | .first => 2
    | .second => k + 1
    | .row _ => 2
    | .target _ => 1
  change (∑ u : Vertex k, d u) = _
  rw [← Equiv.sum_comp (vertexEquiv k).symm d, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_three]
  simp [vertexEquiv, d]
  omega

/-- The graph lists have a fixed first neighbor and this many additional slots. -/
def tailLength (k L : ℕ) : Vertex k → ℕ
  | .root => k
  | .first => 1
  | .second => k
  | .row _ => L
  | .target _ => 0

/-- The publicly known length of a graph list. -/
def listLength (k L : ℕ) (u : Vertex k) : ℕ := tailLength k L u + 1

/-- Every row length satisfies the source model's bound when the hidden-slot count does. -/
theorem list_length_le_card_vertex {k L : ℕ} (hL : L ≤ 2 * k + 2) (u : Vertex k) :
    listLength k L u ≤ Fintype.card (Vertex k) := by
  rw [card_vertex]
  cases u <;> simp [listLength, tailLength] <;> omega

/-- The graph's first slot is independent of the gadget input. -/
def firstNeighbor {k : ℕ} : Vertex k → Vertex k
  | .root => first
  | _ => root

/-- The subsequent slots are fixed on the auxiliary rows, and all but one are holes on a
query row. -/
def tailSlots {k L : ℕ} (X : Input k L) : (u : Vertex k) → Fin (tailLength k L u) → Option (Vertex k)
  | .root, j => some (row j)
  | .first, _ => some second
  | .second, j => some (target j)
  | .row i, j =>
    let slot : Fin L := j
    if (X i).1 = slot then some (hiddenNeighbor i (X i).2) else none
  | .target _, j => Fin.elim0 j

/-- Attach one fixed first cell to a fixed-length optional tail. The natural index zero
is the paper's position one. -/
def prependCell {V : Type} {w : ℕ} (firstCell : V) (tail : Fin w → Option V) :
    ℕ → Option V
  | 0 => some firstCell
  | j + 1 => if hj : j < w then tail ⟨j, hj⟩ else none

/-- The valid entries among the fixed first value and optional remaining cells. -/
private theorem prepend_cell_some_iff {V : Type} {w : ℕ} (f : V) (rest : Fin w → Option V)
    (v : V) :
    (∃ j : Fin (w + 1), prependCell f rest j.val = some v) ↔
      v = f ∨ ∃ j : Fin w, rest j = some v := by
  constructor
  · rintro ⟨⟨j, hj⟩, hcell⟩
    cases j with
    | zero =>
      left
      exact (Option.some.inj hcell).symm
    | succ j =>
      have hj' : j < w := Nat.lt_of_succ_lt_succ hj
      right
      exact ⟨⟨j, hj'⟩, by simpa [prependCell, hj'] using hcell⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    · refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_⟩
      simpa [prependCell, j.isLt] using hj

/-- The actual legal-list answer, returning none for a hole. -/
def listCell {k L : ℕ} (X : Input k L) (u : Vertex k) (j : Fin (listLength k L u)) :
    Option (Vertex k) :=
  prependCell (firstNeighbor u) (tailSlots X u) j.val

/-- The sole non-hole tail entry of a query row is its chosen endpoint. -/
private theorem exists_hidden_cell {k L : ℕ} (X : Input k L) (i : Fin k) (v : Vertex k) :
    (∃ j : Fin L, tailSlots X (row i) j = some v) ↔ v = hiddenNeighbor i (X i).2 := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases he : (X i).1 = j
    · simpa [tailSlots, he, eq_comm] using hj
    · simp [tailSlots, he] at hj
  · intro h
    subst v
    exact ⟨(X i).1, by simp [tailSlots]⟩

/-- The given hole-permitting list describes exactly the intended directed edges. -/
theorem list_cell_some_iff_adj {k L : ℕ} (X : Input k L) (u v : Vertex k) :
    (∃ j : Fin (listLength k L u), listCell X u j = some v) ↔ Adj X u v := by
  change (∃ j : Fin (tailLength k L u + 1),
    prependCell (firstNeighbor u) (tailSlots X u) j.val = some v) ↔ Adj X u v
  rw [prepend_cell_some_iff]
  cases u with
  | root => simp [firstNeighbor, tailSlots, Adj, tailLength, eq_comm]
  | first => simp [firstNeighbor, tailSlots, Adj, tailLength, eq_comm]
  | second => simp [firstNeighbor, tailSlots, Adj, tailLength, eq_comm]
  | row i =>
    change (v = root ∨ ∃ j : Fin L, tailSlots X (row i) j = some v) ↔
      v = root ∨ v = hiddenNeighbor i (X i).2
    exact or_congr Iff.rfl (exists_hidden_cell X i v)
  | target i => simp [firstNeighbor, tailLength, Adj]

/-- Decode the two possible marked input bits of a query-row slot. -/
def decodeBits {k : ℕ} (i : Fin k) (negative positive : Bool) : Option (Vertex k) :=
  if negative then some first else if positive then some (target i) else none

/-- A query-row tail answer is exactly the two-bit decoder. -/
theorem tail_slot_two_bit_simulation {k L : ℕ} (X : Input k L) (i : Fin k) (j : Fin L) :
    tailSlots X (row i) j = decodeBits i (inputBit X i j false) (inputBit X i j true) := by
  cases h : X i with
  | mk slot flag =>
    by_cases hs : slot = j <;> cases flag <;> simp [tailSlots, decodeBits, inputBit, h, hs,
      hiddenNeighbor]

/-- Every legal list slot has either a publicly fixed answer or one computable from the two
input bits of a single row-slot pair. -/
theorem list_cell_fixed_or_two_bits {k L : ℕ} (u : Vertex k) (j : Fin (listLength k L u)) :
    (∃ ans, ∀ X : Input k L, listCell X u j = ans) ∨
      ∃ i : Fin k, ∃ s : Fin L, ∀ X : Input k L,
        listCell X u j = decodeBits i (inputBit X i s false) (inputBit X i s true) := by
  cases u with
  | root => exact .inl ⟨prependCell first (fun i : Fin k => some (row i)) j.val, fun _ => rfl⟩
  | first => exact .inl ⟨prependCell root (fun _ : Fin 1 => some second) j.val, fun _ => rfl⟩
  | second => exact .inl ⟨prependCell root (fun i : Fin k => some (target i)) j.val, fun _ => rfl⟩
  | target i => exact .inl ⟨prependCell root (fun s : Fin 0 => Fin.elim0 s) j.val, fun _ => rfl⟩
  | row i =>
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => exact .inl ⟨some root, fun _ => rfl⟩
    | succ j =>
      have hj' : j < L := Nat.lt_of_succ_lt_succ hj
      refine .inr ⟨i, ⟨j, hj'⟩, fun X => ?_⟩
      rw [listCell]
      change (if h : j < L then tailSlots X (row i) ⟨j, h⟩ else none) = _
      rw [dite_eq_left hj']
      exact tail_slot_two_bit_simulation X i ⟨j, hj'⟩

/-- Exactly `d` directed steps between two vertices, allowing repeated vertices. -/
def ReachIn {k L : ℕ} (X : Input k L) : ℕ → Vertex k → Vertex k → Prop
  | 0, u, v => u = v
  | d + 1, u, v => ∃ a, Adj X u a ∧ ReachIn X d a v

/-- Concatenating two paths adds their lengths. -/
theorem reach_in_add {k L : ℕ} (X : Input k L) {d e : ℕ} {u v w : Vertex k}
    (h₁ : ReachIn X d u v) (h₂ : ReachIn X e v w) : ReachIn X (d + e) u w := by
  induction d generalizing u with
  | zero =>
    have hu : u = v := h₁
    simpa [hu] using h₂
  | succ d ih =>
    obtain ⟨a, ha, hpath⟩ := h₁
    rw [Nat.succ_add]
    exact ⟨a, ha, ih hpath⟩

/-- There is a fixed length-three path from the root to each target. -/
theorem target_reachable_in_three {k L : ℕ} (X : Input k L) (i : Fin k) :
    ReachIn X 3 root (target i) :=
  ⟨first, .inl rfl, second, .inr rfl, target i, .inr ⟨i, rfl⟩, rfl⟩

/-- Every vertex is reachable from the root. -/
theorem reachable_from_root {k L : ℕ} (X : Input k L) (v : Vertex k) :
    ∃ d, ReachIn X d root v := by
  cases v with
  | root => exact ⟨0, rfl⟩
  | first => exact ⟨1, first, .inl rfl, rfl⟩
  | second => exact ⟨2, first, .inl rfl, second, .inr rfl, rfl⟩
  | row i => exact ⟨1, row i, .inr ⟨i, rfl⟩, rfl⟩
  | target i => exact ⟨3, target_reachable_in_three X i⟩

/-- Every vertex is either the root or has an edge directly back to the root. -/
theorem reachable_to_root {k L : ℕ} (X : Input k L) (v : Vertex k) :
    ∃ d, ReachIn X d v root := by
  cases v with
  | root => exact ⟨0, rfl⟩
  | first => exact ⟨1, root, .inl rfl, rfl⟩
  | second => exact ⟨1, root, .inl rfl, rfl⟩
  | row i => exact ⟨1, root, .inl rfl, rfl⟩
  | target i => exact ⟨1, root, rfl, rfl⟩

/-- The input graph is strongly connected, for every slot position and coloring. -/
theorem strongly_connected {k L : ℕ} (X : Input k L) (u v : Vertex k) :
    ∃ d, ReachIn X d u v := by
  obtain ⟨d, hd⟩ := reachable_to_root X u
  obtain ⟨e, he⟩ := reachable_from_root X v
  exact ⟨d + e, reach_in_add X hd he⟩

/-- The target has a two-step path exactly when the corresponding hidden bit is one. -/
theorem target_two_steps_iff {k L : ℕ} (X : Input k L) (i : Fin k) :
    ReachIn X 2 root (target i) ↔ (X i).2 = true := by
  constructor
  · rintro ⟨u, hu, v, hv, hlast⟩
    change v = target i at hlast
    subst v
    change u = first ∨ ∃ j, u = row j at hu
    rcases hu with rfl | ⟨j, rfl⟩
    · simp [Adj] at hv
    · have h : target i = hiddenNeighbor j (X j).2 := by simpa [Adj] using hv
      cases hflag : (X j).2 with
      | false => simp [hiddenNeighbor, hflag] at h
      | true =>
        have hij : i = j := by simpa [hiddenNeighbor, hflag] using h
        simpa [hij] using hflag
  · intro h
    refine ⟨row i, .inr ⟨i, rfl⟩, target i, .inr ?_, rfl⟩
    simp [hiddenNeighbor, h]

/-- The exact layer of an individual target in the constructed graph. -/
def targetLayer {k L : ℕ} (X : Input k L) (i : Fin k) : ℕ :=
  if (X i).2 then 2 else 3

/-- The target layer is its attained and strictly minimal distance from the root. -/
theorem target_layer_exact {k L : ℕ} (X : Input k L) (i : Fin k) :
    ReachIn X (targetLayer X i) root (target i) ∧
      ∀ d < targetLayer X i, ¬ ReachIn X d root (target i) := by
  have hzero : ¬ ReachIn X 0 root (target i) := by simp [ReachIn]
  have hone : ¬ ReachIn X 1 root (target i) := by simp [ReachIn, Adj]
  cases hi : (X i).2 with
  | false =>
    simp only [targetLayer, hi, Bool.false_eq_true, ite_false]
    refine ⟨target_reachable_in_three X i, fun d hd => ?_⟩
    have h : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact hzero
    · exact hone
    · simp [target_two_steps_iff, hi]
  | true =>
    simp only [targetLayer, hi, ite_true]
    refine ⟨(target_two_steps_iff X i).2 hi, fun d hd => ?_⟩
    have h : d = 0 ∨ d = 1 := by omega
    rcases h with rfl | rfl
    · exact hzero
    · exact hone

end Qatlib.Papers.QMatchingFlow05.LayerBfs.SparseGraph
