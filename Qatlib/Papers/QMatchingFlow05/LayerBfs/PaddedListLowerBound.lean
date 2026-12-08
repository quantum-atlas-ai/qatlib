/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QMatchingFlow05.LayerBfs.PaddedListQueries
public import Qatlib.Papers.QMatchingFlow05.LayerBfs.ListQueryFloor
public import Qatlib.Papers.QMatchingFlow05.LayerBfs.SparseListGrowth

@[expose] public section

/-!
# A query lower bound for layer labels when adjacency lists may contain holes

The arrays of [AmbainisSpalek2006], §2 may have more slots than live neighbors.
On the strongly connected family used here all list lengths and live degrees
are independent of the unknown input. An algorithm reporting the graph layers
with success at least one minus the inverse vertex count must distinguish the
parity of the target layers.
-/

set_option autoImplicit false
open scoped Classical Matrix.Norms.L2Operator
open Asymptotics Filter
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.AdversaryBounds.WeightedAdvComp.HiddenRowParity

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs
open SparseGraph

/-- The address, answer register, and arbitrary finite workspace of a native
list-oracle word on the sparse graph family with equally many rows and slots. -/
abbrev SparseSpace (k : ℕ) (W : Type) :=
  (Fin (Fintype.card (ListAddress k k)) × ZMod (2*k+4)) × W

/-- A layer-finding word and a deterministic decoding of its measured output.
The success event requires the correct shortest distance for every vertex. -/
structure SparseLayerAlgorithm (k : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  word : Circuit (SparseSpace k W)
  legal : IsUnitaryCircuit word
  initial : QState (SparseSpace k W)
  normalized : Normalized initial
  readout : SparseSpace k W → Vertex k → ℕ
  correct : ∀ x : Input k k, 1 - 1 / ((2*k+3 : ℕ) : ℝ) ≤ MeasureProb
    (Run (alphabetOracle (W := W) (graphSlotValue x)) word initial)
    (Finset.univ.filter fun z => ∀ u, readout z u = Nat.find (reachable_from_root x u))

/-- A word correct for every permitted array on this family makes at least
`k √k / 16` native neighbor queries. -/
theorem sparse_layer_query_lower {k : ℕ} (hk : 7 ≤ k) {W : Type}
    [Fintype W] [DecidableEq W] (A : SparseLayerAlgorithm k W) :
    (1 / 16 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) ≤ QueryCount A.word := by
  have hk' : 0 < k := by omega
  obtain ⟨he, he'⟩ := list_vertex_error_threshold hk
  have h := graph_list_progress_bound hk' (layerGamma k k) (layer_gamma_hermitian hk')
    (layer_gamma_same_output hk') (by positivity) he (by linarith : (1 : ℝ) / ((2*k+3 : ℕ):ℝ) ≤ 1/2)
    (graph_slot_filter_norm hk' hk') A.word A.initial A.readout A.legal A.normalized A.correct
  rw [layer_gamma_norm hk' hk'] at h
  exact list_query_floor (by exact_mod_cast hk') he he' (Nat.cast_nonneg _)
    (by simpa only [mul_div_assoc] using h)

/-- For a family of native algorithms at the stated success rate, the query
counts are not big-O of `√(nm) log n` with `n` vertices and `m` actual edges. -/
theorem layer_cost_not_edge_count_bound (W : ℕ → Type) [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (A : ∀ k : ℕ, SparseLayerAlgorithm k (W k)) :
    ¬ (fun k : ℕ => ((QueryCount (A k).word : ℕ) : ℝ)) =O[atTop]
      (fun k : ℕ => Real.sqrt ((2*(k:ℝ)+3)*(5*(k:ℝ)+4)) * Real.log (2*(k:ℝ)+3)) := by
  apply row_search_cost_not_is_big_o (a := 1/16) (by norm_num)
  filter_upwards [eventually_ge_atTop 7] with k hk
  simpa only [mul_assoc] using sparse_layer_query_lower hk (A k)

end Qatlib.Papers.QMatchingFlow05.LayerBfs
