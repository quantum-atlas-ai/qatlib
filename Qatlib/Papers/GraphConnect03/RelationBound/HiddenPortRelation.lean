/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.RelationBound.ParityOracles
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Changed-coordinate counts for hidden-port lists

In the list construction of [DurrMhallaLei2003], Theorem 4, a move flips one
crossing bit and relocates both forward ports. Each input has exactly
`p * (k - 1)^2` neighbours. At a changed list entry, exactly one endpoint
uses the forward port there, which bounds the product of loads by
`(k - 1)^3`. The resulting positive adversary factor is
`p * sqrt (k - 1)`; the conversion to a total-vertex estimate requires a
separate size hypothesis. This construction does not assert regular indegree.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GraphConnect03.RelationBound
open Qatlib.Papers.GraphConnect03.MainResults.LowerBounds

/-- A relation edge changes only one column, flipping its bit and moving both forward ports. -/
def HiddenPortRelated {p k : ℕ} (x y : HiddenPortInput p k) : Prop :=
  ∃ i, (y i).1 = !(x i).1 ∧ (∀ b, (y i).2 b ≠ (x i).2 b) ∧
    ∀ j, j ≠ i → y j = x j

/-- Changing a column is reversible, with the same column witnessing the reverse relation. -/
theorem hidden_port_related_symm {p k : ℕ} {x y : HiddenPortInput p k}
    (h : HiddenPortRelated x y) : HiddenPortRelated y x := by
  obtain ⟨i, hb, hp, hoff⟩ := h
  exact ⟨i, by rw [hb, Bool.not_not], fun b => Ne.symm (hp b),
    fun j hj => (hoff j hj).symm⟩

/-- Related inputs have opposite parities, hence opposite strong-connectivity answers. -/
theorem hidden_port_related_parity {p k : ℕ} [NeZero p] {x y : HiddenPortInput p k}
    (h : HiddenPortRelated x y) :
    parityOf (fun j => (y j).1) = !parityOf (fun j => (x j).1) := by
  obtain ⟨i, hb, _, hoff⟩ := h
  have heq : (fun j => (y j).1) = Function.update (fun j => (x j).1) i (!(x i).1) := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa using hb
    · rw [Function.update_of_ne hj, hoff j hj]
  rw [heq, parity_update_not]

section

open Classical Finset

/-- All ordered choices of new forward ports, each distinct from its old port. -/
noncomputable def portChoices {k : ℕ} [NeZero k] (ports : Bool → ZMod k) :
    Finset (ZMod k × ZMod k) :=
  (univ.erase (ports false)) ×ˢ (univ.erase (ports true))

/-- Both tracks have `k - 1` independent choices. -/
theorem port_choices_card {k : ℕ} [NeZero k] (ports : Bool → ZMod k) :
    (portChoices ports).card = (k - 1)^2 := by
  simp [portChoices, card_erase_of_mem, pow_two]

/-- The concrete move specified by a column and the new false- and true-track ports. -/
noncomputable def movePorts {p k : ℕ} [NeZero p] (x : HiddenPortInput p k)
    (i : ZMod p) (ports : ZMod k × ZMod k) : HiddenPortInput p k :=
  Function.update x i (!(x i).1, fun b => if b then ports.2 else ports.1)

/-- Every move is recovered uniquely from its output, starting at a fixed input. -/
theorem move_ports_injective {p k : ℕ} [NeZero p] (x : HiddenPortInput p k) :
    Function.Injective (fun t : Σ _ : ZMod p, ZMod k × ZMod k => movePorts x t.1 t.2) := by
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
  by_cases hij : i = j
  · subst j
    have he := congrFun h i
    simp only [movePorts, Function.update_self, Prod.mk.injEq, true_and] at he
    have hac := congrFun he false
    have hbd := congrFun he true
    simp at hac hbd
    subst c
    subst d
    rfl
  · have he := congrArg (fun y : HiddenPortInput p k => (y i).1) h
    simp only [movePorts, Function.update_self, Function.update_of_ne hij] at he
    cases hi : (x i).1 <;> simp [hi] at he

/-- The finite set of neighbours consists of all legal column and port choices. -/
noncomputable def hiddenPortNeighbors {p k : ℕ} [NeZero p] [NeZero k]
    (x : HiddenPortInput p k) : Finset (HiddenPortInput p k) :=
  (univ.sigma fun i => portChoices (x i).2).image
    (fun t => movePorts x t.1 t.2)

/-- The enumeration contains exactly the inputs related by a single legal move. -/
theorem mem_hidden_port_neighbors {p k : ℕ} [NeZero p] [NeZero k]
    {x y : HiddenPortInput p k} : y ∈ hiddenPortNeighbors x ↔ HiddenPortRelated x y := by
  constructor
  · simp only [hiddenPortNeighbors, mem_image, mem_sigma, mem_univ, true_and, portChoices,
      mem_product, mem_erase]
    rintro ⟨⟨i, a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine ⟨i, by simp [movePorts], ?_, fun j hj => Function.update_of_ne hj ..⟩
    intro track
    cases track
    · simpa [movePorts] using ha.1
    · simpa [movePorts] using hb.1
  · rintro ⟨i, hbit, hp, hoff⟩
    refine mem_image.mpr ⟨⟨i, (y i).2 false, (y i).2 true⟩, ?_, ?_⟩
    · simp [portChoices, hp]
    · funext j
      by_cases hj : j = i
      · subst j
        simp only [movePorts, Function.update_self]
        refine Prod.ext hbit.symm ?_
        funext b
        cases b <;> rfl
      · rw [movePorts, Function.update_of_ne hj, hoff j hj]

/-- The adversary degree is exactly `p * (k - 1)^2` at every input on either side. -/
theorem hidden_port_degree {p k : ℕ} [NeZero p] [NeZero k] (x : HiddenPortInput p k) :
    (hiddenPortNeighbors x).card = p * (k - 1)^2 := by
  rw [hiddenPortNeighbors, card_image_of_injective _ (move_ports_injective x), card_sigma]
  simp [port_choices_card]

/-- The changed-coordinate load counts neighbours whose actual oracle answer differs from the
answer at the base input. -/
noncomputable def hiddenPortLoad {p k : ℕ} [NeZero p] [NeZero k]
    (x : HiddenPortInput p k) (q : HiddenPortVertex p k × ZMod k) : ℕ :=
  ((hiddenPortNeighbors x).filter fun y => hiddenPortList x q ≠ hiddenPortList y q).card

/-- A changed entry in a layered row identifies the moved column. -/
theorem hidden_port_changed_column {p k : ℕ} {x y : HiddenPortInput p k}
    {i : ZMod p} {b : Bool} {j : ZMod k}
    (h : HiddenPortRelated x y)
    (hc : hiddenPortList x (Sum.inl (i, b), j) ≠ hiddenPortList y (Sum.inl (i, b), j)) :
    (y i).1 = !(x i).1 ∧ (∀ t, (y i).2 t ≠ (x i).2 t) ∧
      ∀ l, l ≠ i → y l = x l := by
  obtain ⟨l, hbit, hp, hoff⟩ := h
  by_cases hi : i = l
  · subst l
    exact ⟨hbit, hp, hoff⟩
  · exact (hc (hidden_port_list_eq_of_local x y i b j (Or.inl (hoff i hi).symm))).elim

/-- At any layered entry the load is at most the number of moves in that column. -/
theorem hidden_port_load_le_sq {p k : ℕ} [NeZero p] [NeZero k]
    (x : HiddenPortInput p k) (i : ZMod p) (b : Bool) (j : ZMod k) :
    hiddenPortLoad x (Sum.inl (i, b), j) ≤ (k - 1)^2 := by
  rw [hiddenPortLoad, ← port_choices_card (x i).2]
  refine card_le_card_of_injOn (fun y : HiddenPortInput p k => ((y i).2 false, (y i).2 true))
    ?_ ?_
  · intro y hy
    obtain ⟨_, hp, _⟩ := hidden_port_changed_column
      (mem_hidden_port_neighbors.mp (mem_filter.mp hy).1) (mem_filter.mp hy).2
    simp [portChoices, hp]
  · intro y hy z hz h
    obtain ⟨hyb, _, hyo⟩ := hidden_port_changed_column
      (mem_hidden_port_neighbors.mp (mem_filter.mp hy).1) (mem_filter.mp hy).2
    obtain ⟨hzb, _, hzo⟩ := hidden_port_changed_column
      (mem_hidden_port_neighbors.mp (mem_filter.mp hz).1) (mem_filter.mp hz).2
    funext l
    by_cases hl : l = i
    · subst l
      refine Prod.ext (hyb.trans hzb.symm) ?_
      funext t
      cases t
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · rw [hyo l hl, hzo l hl]

/-- At a non-forward entry the new forward port is fixed by the queried coordinate, leaving
only `k - 1` choices. -/
theorem hidden_port_load_le_of_nonforward {p k : ℕ} [NeZero p] [NeZero k]
    (x : HiddenPortInput p k) (i : ZMod p) (b : Bool) (j : ZMod k)
    (hj : j ≠ (x i).2 b) : hiddenPortLoad x (Sum.inl (i, b), j) ≤ k - 1 := by
  have hcard : (univ.erase ((x i).2 (!b))).card = k - 1 := by
    simp [card_erase_of_mem]
  rw [hiddenPortLoad, ← hcard]
  have forward {y : HiddenPortInput p k}
      (hc : hiddenPortList x (Sum.inl (i, b), j) ≠ hiddenPortList y (Sum.inl (i, b), j)) :
      (y i).2 b = j := by
    by_contra hn
    exact hc (hidden_port_list_eq_of_local x y i b j (Or.inr ⟨hj, Ne.symm hn⟩))
  refine card_le_card_of_injOn (fun y : HiddenPortInput p k => (y i).2 (!b)) ?_ ?_
  · intro y hy
    obtain ⟨_, hp, _⟩ := hidden_port_changed_column
      (mem_hidden_port_neighbors.mp (mem_filter.mp hy).1) (mem_filter.mp hy).2
    simp [hp]
  · intro y hy z hz h
    obtain ⟨hyb, _, hyo⟩ := hidden_port_changed_column
      (mem_hidden_port_neighbors.mp (mem_filter.mp hy).1) (mem_filter.mp hy).2
    obtain ⟨hzb, _, hzo⟩ := hidden_port_changed_column
      (mem_hidden_port_neighbors.mp (mem_filter.mp hz).1) (mem_filter.mp hz).2
    have he := (forward (mem_filter.mp hy).2).trans (forward (mem_filter.mp hz).2).symm
    funext l
    by_cases hl : l = i
    · subst l
      refine Prod.ext (hyb.trans hzb.symm) ?_
      funext t
      cases b <;> cases t <;> first | exact h | exact he
    · rw [hyo l hl, hzo l hl]

/-- On a relation edge and a changed entry, the two endpoint loads have product at most
`(k - 1)^3`. -/
theorem hidden_port_load_product {p k : ℕ} [NeZero p] [NeZero k]
    {x y : HiddenPortInput p k} (h : HiddenPortRelated x y)
    (q : HiddenPortVertex p k × ZMod k) (hc : hiddenPortList x q ≠ hiddenPortList y q) :
    hiddenPortLoad x q * hiddenPortLoad y q ≤ (k - 1)^3 := by
  obtain ⟨v | v, j⟩ := q
  · obtain ⟨i, b⟩ := v
    by_cases hj : j = (x i).2 b
    · have hy : j ≠ (y i).2 b := by
        rw [hj]
        exact Ne.symm ((hidden_port_changed_column h hc).2.1 b)
      simpa [pow_succ] using Nat.mul_le_mul
        (hidden_port_load_le_sq x i b j) (hidden_port_load_le_of_nonforward y i b j hy)
    · rw [mul_comm, pow_succ]
      exact Nat.mul_le_mul (hidden_port_load_le_sq y i b j)
        (hidden_port_load_le_of_nonforward x i b j hj)
  · exact (hc (hidden_port_list_clique x y v j)).elim

end

end Qatlib.Papers.GraphConnect03.RelationBound
