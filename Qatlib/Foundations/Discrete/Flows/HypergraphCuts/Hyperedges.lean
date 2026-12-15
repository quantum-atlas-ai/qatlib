/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Weighted hyperedges and cut energy

[LiuEtAl25], Definitions 2.4–2.5, uses the maximum squared potential difference
within each hyperedge. The observable cut counts an edge's weight once when the
edge meets both shores. The access interface records a fixed ordering of distinct
vertices, pads unused positions, and returns the separate size and weight responses.
-/

open scoped BigOperators
open scoped Classical

namespace Qatlib.Foundations.HypergraphCuts.Hyperedges

/-- A finite edge index carries a set of vertices and a nonnegative weight for each edge. -/
structure Hypergraph (V E : Type*) where
  vertices : E → Finset V
  weight : E → ℝ
  nonneg : ∀ e, 0 ≤ weight e

/-- A fixed vertex order and rank bound implement the three edge access responses. -/
structure EdgeAccess (V E : Type*) (rank : ℕ) where
  entries : E → List V
  nodup : ∀ e, (entries e).Nodup
  length_le : ∀ e, (entries e).length ≤ rank
  weight : E → ℝ
  nonneg : ∀ e, 0 ≤ weight e

variable {V E : Type*}

/-- Size response of an edge, independent of any vertex padding. -/
def EdgeAccess.size {rank : ℕ} (A : EdgeAccess V E rank) (e : E) : ℕ :=
  (A.entries e).length

/-- A position within the rank register returns a vertex or the padding symbol. -/
def EdgeAccess.vertex {rank : ℕ} (A : EdgeAccess V E rank) (e : E) (i : Fin rank) : Option V :=
  (A.entries e)[i.val]?

/-- The size and vertex responses agree at every padding position. -/
theorem EdgeAccess.vertex_eq_none_iff {rank : ℕ} (A : EdgeAccess V E rank) (e : E) (i : Fin rank) :
    A.vertex e i = none ↔ A.size e ≤ i.val := by
  simp [EdgeAccess.vertex, EdgeAccess.size]

/-- Forgetting the access ordering retains the vertices and weights of each hyperedge. -/
def EdgeAccess.hypergraph [DecidableEq V] {rank : ℕ} (A : EdgeAccess V E rank) : Hypergraph V E :=
  ⟨fun e => (A.entries e).toFinset, A.weight, A.nonneg⟩

/-- The ordered response has exactly as many entries as the unordered edge has vertices. -/
theorem EdgeAccess.card_vertices_eq_size [DecidableEq V] {rank : ℕ} (A : EdgeAccess V E rank)
    (e : E) : (A.hypergraph.vertices e).card = A.size e :=
  List.toFinset_card_of_nodup (A.nodup e)

/-- List the squared differences in an edge, including zero for edges with no distinct pair. -/
noncomputable def squaredDifferences (s : Finset V) (x : V → ℝ) : Finset ℝ :=
  insert 0 ((s ×ˢ s).image fun uv => (x uv.1 - x uv.2) ^ 2)

/-- The contribution of a unit-weight hyperedge. -/
noncomputable def edgeEnergy (s : Finset V) (x : V → ℝ) : ℝ :=
  (squaredDifferences s x).max' (by simp [squaredDifferences])

/-- Zero bounds the contribution of a unit-weight edge from below. -/
theorem edgeEnergy_nonneg (s : Finset V) (x : V → ℝ) : 0 ≤ edgeEnergy s x :=
  Finset.le_max' _ _ (by simp [squaredDifferences])

/-- Every squared pair difference is bounded by the unit-weight edge energy. -/
theorem pair_sq_le_edgeEnergy (s : Finset V) (x : V → ℝ) {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
    (x u - x v) ^ 2 ≤ edgeEnergy s x := by
  unfold edgeEnergy
  apply Finset.le_max'
  unfold squaredDifferences
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩

/-- A nonnegative upper bound on each squared difference bounds the unit-weight edge energy. -/
theorem edgeEnergy_le (s : Finset V) (x : V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u ∈ s, ∀ v ∈ s, (x u - x v) ^ 2 ≤ c) : edgeEnergy s x ≤ c := by
  apply Finset.max'_le
  intro y hy
  unfold squaredDifferences at hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hc
  · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hy
    exact h u (Finset.mem_product.mp huv).1 v (Finset.mem_product.mp huv).2

/-- A hyperedge crosses when it meets both shores. -/
def Crosses (s : Finset V) (shore : V → Bool) : Prop :=
  (∃ u ∈ s, shore u = true) ∧ (∃ v ∈ s, shore v = false)

/-- The real indicator of a Boolean shore. -/
def indicator (shore : V → Bool) (v : V) : ℝ := if shore v then 1 else 0

/-- The indicator has hyperedge energy one on a crossing edge and zero otherwise. -/
theorem edgeEnergy_indicator (s : Finset V) (shore : V → Bool) :
    edgeEnergy s (indicator shore) = (if Crosses s shore then 1 else 0 : ℝ) := by
  by_cases h : Crosses s shore
  · simp only [h, ite_true]
    apply le_antisymm
    · apply edgeEnergy_le _ _ zero_le_one
      intro u _ v _
      cases hu : shore u <;> cases hv : shore v <;> norm_num [indicator, hu, hv]
    · obtain ⟨⟨u, hu, hsu⟩, ⟨v, hv, hsv⟩⟩ := h
      simpa [indicator, hsu, hsv] using pair_sq_le_edgeEnergy s (indicator shore) hu hv
  · simp only [h, ite_false]
    refine le_antisymm (edgeEnergy_le _ _ le_rfl ?_) (edgeEnergy_nonneg _ _)
    intro u hu v hv
    have hs : shore u = shore v := by
      cases hsu : shore u <;> cases hsv : shore v
      · rfl
      · exact (h ⟨⟨v, hv, hsv⟩, ⟨u, hu, hsu⟩⟩).elim
      · exact (h ⟨⟨u, hu, hsu⟩, ⟨v, hv, hsv⟩⟩).elim
      · rfl
    simp [indicator, hs]

variable [Fintype E]

/-- Definition 2.4 of [LiuEtAl25]: sum the weighted maximum squared differences. -/
noncomputable def Hypergraph.energy (H : Hypergraph V E) (x : V → ℝ) : ℝ :=
  ∑ e, H.weight e * edgeEnergy (H.vertices e) x

/-- Sum the capacity of each crossing hyperedge once. -/
noncomputable def Hypergraph.cutWeight (H : Hypergraph V E) (shore : V → Bool) : ℝ :=
  ∑ e, if Crosses (H.vertices e) shore then H.weight e else 0

/-- The hypergraph cut value is the energy of its indicator. -/
theorem Hypergraph.energy_indicator (H : Hypergraph V E) (shore : V → Bool) :
    H.energy (indicator shore) = H.cutWeight shore := by
  unfold Hypergraph.energy Hypergraph.cutWeight
  apply Finset.sum_congr rfl
  intro e _
  rw [edgeEnergy_indicator]
  split_ifs <;> simp

end Qatlib.Foundations.HypergraphCuts.Hyperedges
