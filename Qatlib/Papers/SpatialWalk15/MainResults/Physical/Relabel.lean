/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.AllRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equivariance of the graph law and physical Hamiltonian

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Relabel a simple graph by a vertex permutation. -/
def relabel (e : Equiv.Perm V) : Equiv.Perm (SimpleGraph V) where
  toFun := SimpleGraph.map e.toEmbedding
  invFun := SimpleGraph.map e.symm.toEmbedding
  left_inv G := by
    rw [SimpleGraph.map_map]
    have he : e.symm.toEmbedding ∘ e.toEmbedding = id := by ext; simp
    rw [he,SimpleGraph.map_id]
  right_inv G := by
    rw [SimpleGraph.map_map]
    have he : e.toEmbedding ∘ e.symm.toEmbedding = id := by ext; simp
    rw [he,SimpleGraph.map_id]

omit [DecidableEq V] in
/-- The atom of G(n,p) is invariant under all vertex permutations. -/
theorem atom_relabel (p : unitInterval) (e : Equiv.Perm V) (G : SimpleGraph V)
    : atom p (relabel e G) = atom p G := by
  rw [atom_formula,atom_formula]
  change (p:ℝ)^((G.map e.toEmbedding).edgeSet.ncard) *
    (1-p:ℝ)^((Fintype.card V).choose 2 - (G.map e.toEmbedding).edgeSet.ncard) = _
  rw [edgeSet_map,Set.ncard_image_of_injective _ e.toEmbedding.sym2Map.injective]

omit [Fintype V] [DecidableEq V] in
/-- Adjacency is transported exactly. -/
theorem relabel_adj (e : Equiv.Perm V) (G : SimpleGraph V) (i j : V) :
    (relabel e G).Adj (e i) (e j) ↔ G.Adj i j :=
  map_adj_apply (f := e.toEmbedding)

/-- If two graph events correspond by relabeling, their probabilities
agree for the same parameter. -/
theorem chance_relabel (p : unitInterval) (e : Equiv.Perm V) (P Q : SimpleGraph V → Prop)
    (h : ∀ G, P G ↔ Q (relabel e G)) :
    chance p {G | P G} = chance p {G | Q G} := by
  rw [chance_mean,chance_mean,mean,mean]
  apply Fintype.sum_equiv (relabel e)
  intro G
  simp only [Set.mem_ofPred_eq,atom_relabel,h]

/-- Relabel both axes, including the site carrying the oracle. -/
theorem generator_relabel (e : Equiv.Perm V) (G : SimpleGraph V) (i : V) (γ : ℝ) :
    graphWalk (relabel e G) (e i) γ =
      Matrix.reindexAlgEquiv ℂ ℂ e (graphWalk G i γ) := by
  ext u v
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨v,rfl⟩ := e.surjective v
  simp [Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,graphWalk,mark,diagonal_apply,
    adjMatrix_apply,relabel_adj]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
