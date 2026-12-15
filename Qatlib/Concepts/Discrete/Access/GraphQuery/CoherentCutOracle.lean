/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle
public import Qatlib.Concepts.Circuit.Synthesis.GateArtifacts.CleanReset
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Weighted cut queries

A nonnegative symmetric adjacency table induces a cut value by summing each crossing
edge once. The cut oracle adds an encoded cut value coherently to a response register.
For exact classical responses, three cut calls recover the weight between disjoint
sets, hence both weighted adjacency and the presence of a crossing edge. Conversely,
a cut is the sum of the adjacency responses on its crossing rectangle. Charges count
the calls made by these fixed schedules, including a call whose address is repeated.
The coherent version loads three cut values, updates the answer, and clears the
cut registers with three inverse calls.
-/

namespace Qatlib.Concepts.GraphQuery.CoherentCutOracle

open scoped BigOperators
open Qatlib.Concepts.HspRecovery.CyclicRecovery (AddOracle addOracleEquiv addOracle_unitary)

open Qatlib.Concepts.GateArtifacts.CleanReset (wordPerm)

variable {V G R : Type*}

/-- A loopless undirected graph with nonnegative integer edge weights. -/
structure WeightedGraph (V : Type*) where
  weight : V → V → ℕ
  symmetric : ∀ u v, weight u v = weight v u
  loopless : ∀ v, weight v v = 0

/-- Sum the adjacency weights over a rectangle of ordered pairs. -/
def crossWeight (g : WeightedGraph V) (s t : Finset V) : ℕ :=
  ∑ u ∈ s, ∑ v ∈ t, g.weight u v

/-- Transposing the rectangle preserves its weight for an undirected graph. -/
theorem cross_weight_comm (g : WeightedGraph V) (s t : Finset V) :
    crossWeight g s t = crossWeight g t s := by
  unfold crossWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun u _ => g.symmetric u v

variable [DecidableEq V]

/-- Disjoint unions of row addresses give additive rectangle weights. -/
theorem cross_weight_union_left (g : WeightedGraph V) {s t : Finset V}
    (h : Disjoint s t) (u : Finset V) :
    crossWeight g (s ∪ t) u = crossWeight g s u + crossWeight g t u :=
  Finset.sum_union h

/-- Disjoint unions of column addresses give additive rectangle weights. -/
theorem cross_weight_union_right (g : WeightedGraph V) (s : Finset V)
    {t u : Finset V} (h : Disjoint t u) :
    crossWeight g s (t ∪ u) = crossWeight g s t + crossWeight g s u := by
  rw [cross_weight_comm g s (t ∪ u), cross_weight_union_left g h,
    cross_weight_comm g t s, cross_weight_comm g u s]

variable [Fintype V]

/-- The weighted cut of a set counts each edge to its complement once. -/
def cutValue (g : WeightedGraph V) (s : Finset V) : ℕ :=
  crossWeight g s (Finset.univ \ s)

/-- The complement of the first set splits into the second set and the outside of their union. -/
private theorem complement_partition {s t : Finset V} (h : Disjoint s t) :
    Finset.univ \ s = t ∪ (Finset.univ \ (s ∪ t)) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro hs
    by_cases ht : v ∈ t
    · exact Or.inl ht
    · exact Or.inr (not_or.mpr ⟨hs, ht⟩)
  · rintro (ht | hst)
    · exact fun hs => Finset.disjoint_left.mp h hs ht
    · exact fun hs => hst (Or.inl hs)

/-- The second set is disjoint from the outside of the union. -/
private theorem disjoint_outside (s t : Finset V) :
    Disjoint t (Finset.univ \ (s ∪ t)) := by
  apply Finset.disjoint_left.mpr
  intro v ht hv
  exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right s ht)

/-- Summing two disjoint cuts counts the edges between the two sets twice. -/
theorem cut_union_double_count (g : WeightedGraph V) {s t : Finset V} (h : Disjoint s t) :
    cutValue g s + cutValue g t = cutValue g (s ∪ t) + 2 * crossWeight g s t := by
  have ht : Finset.univ \ t = s ∪ (Finset.univ \ (s ∪ t)) := by
    simpa only [Finset.union_comm t s] using complement_partition h.symm
  unfold cutValue
  rw [complement_partition h, ht, cross_weight_union_right g s (disjoint_outside s t)]
  rw [cross_weight_union_right g t (by simpa only [Finset.union_comm t s] using disjoint_outside t s)]
  rw [cross_weight_union_left g h, cross_weight_comm g t s]
  omega

/-- The coherent cut query preserves the set register and adds the encoded cut value. -/
def cutPermutation [AddGroup G] (encode : ℕ → G) (g : WeightedGraph V) :
    Equiv.Perm (Finset V × G) :=
  addOracleEquiv fun s => encode (cutValue g s)

/-- The inverse cut query subtracts the same encoded value from the response register. -/
theorem cut_permutation_inverse [AddGroup G] (encode : ℕ → G) (g : WeightedGraph V)
    (s : Finset V) (y : G) : (cutPermutation encode g).symm (s, y) = (s, y - encode (cutValue g s)) :=
  rfl

/-- Preparing the response register at zero records the encoded natural cut value. -/
theorem cut_permutation_zero [AddGroup G] (encode : ℕ → G) (g : WeightedGraph V)
    (s : Finset V) : cutPermutation encode g (s, 0) = (s, encode (cutValue g s)) := by
  simp [cutPermutation]

/-- The coherent cut unitary is the linear extension of addition on each set-address fibre. -/
noncomputable def cutMatrix [AddCommGroup G] [Fintype G] [DecidableEq G]
    (encode : ℕ → G) (g : WeightedGraph V) : Matrix (Finset V × G) (Finset V × G) ℂ :=
  AddOracle fun s => encode (cutValue g s)

/-- Every finite encoded cut operator is unitary. -/
theorem cut_matrix_unitary [AddCommGroup G] [Fintype G] [DecidableEq G]
    (encode : ℕ → G) (g : WeightedGraph V) :
    cutMatrix encode g ∈ Matrix.unitaryGroup (Finset V × G) ℂ :=
  addOracle_unitary _

/-- Ask for the two individual cuts and their union in that order. -/
def rectangleRequests (s t : Finset V) : List (Finset V) :=
  [s, t, s ∪ t]

/-- Decode a transcript of three cuts for a disjoint rectangle. -/
def rectangleDecode : List ℕ → ℕ
  | [left, right, union] => (left + right - union) / 2
  | _ => 0

/-- The three-cut decoder gives the rectangle weight on disjoint sets. -/
theorem rectangle_decode_eq (g : WeightedGraph V) {s t : Finset V} (h : Disjoint s t) :
    rectangleDecode ((rectangleRequests s t).map (cutValue g)) = crossWeight g s t := by
  have hc := cut_union_double_count g h
  change (cutValue g s + cutValue g t - cutValue g (s ∪ t)) / 2 = crossWeight g s t
  omega

/-- A diagonal adjacency entry costs no queries, and a distinct pair uses singleton cuts. -/
def adjacencyRequests (u v : V) : List (Finset V) :=
  if u = v then [] else rectangleRequests {u} {v}

/-- The singleton decoder recovers the weighted adjacency entry at the stated query charge. -/
theorem adjacency_from_cut_calls (g : WeightedGraph V) (u v : V) :
    rectangleDecode ((adjacencyRequests u v).map (cutValue g)) = g.weight u v ∧
      (adjacencyRequests u v).length = if u = v then 0 else 3 := by
  by_cases h : u = v
  · subst v
    simp [adjacencyRequests, rectangleDecode, g.loopless]
  · have hd : Disjoint ({u} : Finset V) {v} := by simpa
    have hc := rectangle_decode_eq g hd
    simpa [adjacencyRequests, h, rectangleRequests, crossWeight] using hc

/-- The OR response is true when some edge across the rectangle has positive weight. -/
def edgeOr (g : WeightedGraph V) (s t : Finset V) : Bool :=
  decide (0 < crossWeight g s t)

omit [DecidableEq V] [Fintype V] in
/-- The OR response detects exactly the presence of at least one positive-weight edge. -/
theorem edge_or_eq_true_iff (g : WeightedGraph V) (s t : Finset V) :
    edgeOr g s t = true ↔ ∃ u ∈ s, ∃ v ∈ t, 0 < g.weight u v := by
  rw [edgeOr, decide_eq_true_eq]
  constructor
  · intro hp
    by_contra! h
    have hz : ∀ u ∈ s, (∑ v ∈ t, g.weight u v) = 0 := fun u hu =>
      Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h u hu v hv)
    change 0 < ∑ u ∈ s, ∑ v ∈ t, g.weight u v at hp
    rw [Finset.sum_eq_zero hz] at hp
    exact Nat.lt_irrefl 0 hp
  · rintro ⟨u, hu, v, hv, hw⟩
    apply Nat.lt_of_lt_of_le hw
    calc
      g.weight u v ≤ ∑ b ∈ t, g.weight u b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
      _ ≤ crossWeight g s t :=
        Finset.single_le_sum (f := fun a => ∑ b ∈ t, g.weight a b) (fun _ _ => Nat.zero_le _) hu

/-- Three cut responses decide the OR query on disjoint sets. -/
theorem edge_or_from_cut_calls (g : WeightedGraph V) {s t : Finset V} (h : Disjoint s t) :
    decide (0 < rectangleDecode ((rectangleRequests s t).map (cutValue g))) = edgeOr g s t ∧
      (rectangleRequests s t).length = 3 := by
  rw [rectangle_decode_eq g h]
  exact ⟨rfl, rfl⟩

/-- Query the adjacency entries in the cut rectangle once each. -/
def cutAdjacencyRequests (s : Finset V) : Finset (V × V) :=
  s.product (Finset.univ \ s)

/-- A cut is the sum of the responses on its cut rectangle, at one query per ordered address. -/
theorem cut_from_adjacency_calls (g : WeightedGraph V) (s : Finset V) :
    (∑ p ∈ cutAdjacencyRequests s, g.weight p.1 p.2) = cutValue g s ∧
      (cutAdjacencyRequests s).card = s.card * (Finset.univ \ s).card := by
  exact ⟨Finset.sum_product s _ (fun p : V × V => g.weight p.1 p.2), Finset.card_product ..⟩

omit [DecidableEq V] [Fintype V] in
/-- The OR response can also be obtained by querying every adjacency entry in its rectangle. -/
theorem edge_or_from_adjacency_calls (g : WeightedGraph V) (s t : Finset V) :
    decide (0 < ∑ p ∈ s.product t, g.weight p.1 p.2) = edgeOr g s t ∧
      (s.product t).card = s.card * t.card := by
  refine ⟨?_, Finset.card_product s t⟩
  exact congrArg (fun k : ℕ => decide (0 < k))
    (Finset.sum_product s t (fun p : V × V => g.weight p.1 p.2))

/-- Two set addresses, an answer, and three temporary registers for cut values. -/
abbrev RectangleRegisters (V R G : Type*) :=
  ((Finset V × Finset V) × R) × (G × G × G)

/-- Lift one cut query to one of the three temporary registers while preserving the answer. -/
def loadRectangleCut [AddGroup G] (R : Type*)
    (address : Finset V × Finset V → Finset V) (place : G → G × G × G)
    (encode : ℕ → G) (g : WeightedGraph V) : Equiv.Perm (RectangleRegisters V R G) :=
  addOracleEquiv fun control => place (cutPermutation encode g (address control.1, 0)).2

/-- Load the left, right, and union cut values into separate temporary registers. -/
def rectangleLoads [AddGroup G] (R : Type*) (encode : ℕ → G) (g : WeightedGraph V) :
    List (Equiv.Perm (RectangleRegisters V R G)) :=
  [loadRectangleCut R Prod.fst (fun z => (z, 0, 0)) encode g,
    loadRectangleCut R Prod.snd (fun z => (0, z, 0)) encode g,
    loadRectangleCut R (fun sets => sets.1 ∪ sets.2) (fun z => (0, 0, z)) encode g]

/-- Add a function of the three temporary responses to the answer register. -/
def writeRectangle [AddGroup R] (decode : G → ℕ) (readout : ℕ → R) :
    Equiv.Perm (RectangleRegisters V R G) :=
  let response := fun (z : G × G × G) =>
    readout (rectangleDecode [decode z.1, decode z.2.1, decode z.2.2])
  { toFun := fun p => ((p.1.1, p.1.2 + response p.2), p.2)
    invFun := fun p => ((p.1.1, p.1.2 - response p.2), p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }

/-- Load three cuts, update the answer, and undo the loads in reverse order. -/
def coherentRectangle [AddGroup G] [AddGroup R] (encode : ℕ → G) (decode : G → ℕ)
    (readout : ℕ → R) (g : WeightedGraph V) : Equiv.Perm (RectangleRegisters V R G) :=
  let loads := rectangleLoads R encode g
  wordPerm (loads ++ [writeRectangle decode readout] ++ loads.reverse.map Equiv.symm)

/-- Count the forward and inverse cut instructions in the coherent rectangle word. -/
def coherentRectangleQueryCount [AddGroup G] (R : Type*) (encode : ℕ → G)
    (g : WeightedGraph V) : ℕ :=
  let loads := rectangleLoads R encode g
  loads.length + (loads.reverse.map Equiv.symm).length

/-- The clean coherent schedule makes exactly three forward and three inverse cut calls. -/
theorem coherent_rectangle_query_count [AddGroup G] (R : Type*) (encode : ℕ → G)
    (g : WeightedGraph V) : coherentRectangleQueryCount R encode g = 6 :=
  rfl

/-- On disjoint addresses with decodable cut values, the word adds the rectangle readout
and returns all three temporary registers to zero. -/
theorem coherent_rectangle_clean [AddGroup G] [AddGroup R]
    (encode : ℕ → G) (decode : G → ℕ) (readout : ℕ → R) (g : WeightedGraph V)
    {s t : Finset V} (hd : Disjoint s t)
    (hcodec : ∀ u, decode (encode (cutValue g u)) = cutValue g u) (y : R) :
    coherentRectangle encode decode readout g (((s, t), y), (0, 0, 0)) =
      (((s, t), y + readout (crossWeight g s t)), (0, 0, 0)) := by
  have hrect : rectangleDecode [cutValue g s, cutValue g t, cutValue g (s ∪ t)] =
      crossWeight g s t := rectangle_decode_eq g hd
  simp [coherentRectangle, rectangleLoads, loadRectangleCut, writeRectangle, wordPerm,
    cut_permutation_zero, Prod.mk_add_mk, Prod.mk_sub_mk, hcodec, hrect]

/-- The clean word on distinct singleton addresses reads weighted adjacency. -/
theorem coherent_adjacency_clean [AddGroup G] [AddGroup R]
    (encode : ℕ → G) (decode : G → ℕ) (readout : ℕ → R) (g : WeightedGraph V)
    {u v : V} (hne : u ≠ v)
    (hcodec : ∀ s, decode (encode (cutValue g s)) = cutValue g s) (y : R) :
    coherentRectangle encode decode readout g ((({u}, {v}), y), (0, 0, 0)) =
      ((({u}, {v}), y + readout (g.weight u v)), (0, 0, 0)) := by
  have hd : Disjoint ({u} : Finset V) {v} := by simpa using hne
  simpa [crossWeight] using coherent_rectangle_clean encode decode readout g hd hcodec y

/-- Thresholding the decoded weight gives a clean coherent OR query on disjoint sets. -/
theorem coherent_edge_or_clean [AddGroup G] [AddGroup R]
    (encode : ℕ → G) (decode : G → ℕ) (onPresent : R) (g : WeightedGraph V)
    {s t : Finset V} (hd : Disjoint s t)
    (hcodec : ∀ u, decode (encode (cutValue g u)) = cutValue g u) (y : R) :
    coherentRectangle encode decode (fun w => if 0 < w then onPresent else 0) g
        (((s, t), y), (0, 0, 0)) =
      (((s, t), y + (if edgeOr g s t then onPresent else 0)), (0, 0, 0)) := by
  simpa [edgeOr] using coherent_rectangle_clean encode decode
    (fun w => if 0 < w then onPresent else 0) g hd hcodec y

/-- When the answer encoding is additive, the same adjacency sweep accumulates the
encoded cut value directly in the answer register. -/
theorem cut_encoding_from_adjacency_calls [AddCommMonoid R]
    (encode : ℕ →+ R) (g : WeightedGraph V) (s : Finset V) :
    (∑ p ∈ cutAdjacencyRequests s, encode (g.weight p.1 p.2)) = encode (cutValue g s) := by
  rw [← map_sum, (cut_from_adjacency_calls g s).1]

end Qatlib.Concepts.GraphQuery.CoherentCutOracle
