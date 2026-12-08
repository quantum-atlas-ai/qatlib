module

import Qatlib.Papers.GraphConnect03.RelationBound.ParityPhaseQueries

/-!
# Graph connectivity relation regression

Three layers and three clique vertices give both a connected and a disconnected
input, distinct forward ports, and a relation with more than one neighbour.
The matrix check inspects an actual changed adjacency entry.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GraphConnectivityRelationRegression

open Qatlib.Concepts.GraphConnect.LowerReduct
open Qatlib.Papers.GraphConnect03.RelationBound
open Qatlib.Papers.GraphConnect03.MainResults.LowerBounds
open scoped Matrix.Norms.L2Operator

/-- All three columns initially run in parallel, with both forward ports at zero. -/
private def x : HiddenPortInput 3 3 := fun _ => (false, fun _ => 0)

/-- Cross the first column and move its two forward ports to distinct nonzero ports. -/
private noncomputable def y : HiddenPortInput 3 3 := movePorts x 0 (1, 2)

/-- The concrete graph pair is a legal adversary move. -/
private theorem pair_related : HiddenPortRelated x y := by
  refine ⟨0, by simp [y, movePorts], ?_, fun j hj => Function.update_of_ne hj ..⟩
  intro b
  cases b <;> simp [x, y, movePorts]; decide

/-- The two concrete labels separate disconnected and strongly connected inputs. -/
private theorem answers_differ :
    hiddenPortAnswer x = false ∧ hiddenPortAnswer y = true := by
  have hx : hiddenPortAnswer x = false := by
    simp [hiddenPortAnswer, parityOf, x]
  refine ⟨hx, ?_⟩
  exact (hidden_port_related_parity pair_related).trans (congrArg Bool.not hx)

/-- The label difference certifies opposite answers for actual list graph reachability. -/
private theorem connectivity_differs :
    (¬ ∀ u v, Relation.ReflTransGen (fun a b => ∃ j, hiddenPortList x (a, j) = b) u v) ∧
    (∀ u v, Relation.ReflTransGen (fun a b => ∃ j, hiddenPortList y (a, j) = b) u v) := by
  rw [hidden_port_strong_iff x (by decide), hidden_port_strong_iff y (by decide)]
  change (¬ hiddenPortAnswer x = true) ∧ hiddenPortAnswer y = true
  rw [answers_differ.1, answers_differ.2]
  decide

/-- A nine-vertex list has injective rows and a positive relation degree with bounded load. -/
private theorem concrete_list_counts :
    Fintype.card (HiddenPortVertex 3 3) = 9 ∧
      Function.Injective (fun j => hiddenPortList x (Sum.inl (0, false), j)) ∧
      (hiddenPortNeighbors x).card = 12 ∧
      0 < hiddenPortLoad x (Sum.inl (0, false), 0) ∧
      hiddenPortLoad x (Sum.inl (0, false), 0) *
        hiddenPortLoad y (Sum.inl (0, false), 0) ≤ 8 := by
  have hc : hiddenPortList x (Sum.inl (0, false), 0) ≠
      hiddenPortList y (Sum.inl (0, false), 0) := by
    have hz : (0 : ZMod 3) ≠ 1 := by decide
    simp [hiddenPortList, gadgetNbr, x, y, movePorts, hz]
  exact ⟨hidden_port_vertex_count 3 3, hidden_port_list_injective _ _,
    hidden_port_degree x, Finset.card_pos.mpr
      ⟨y, Finset.mem_filter.mpr ⟨mem_hidden_port_neighbors.mpr pair_related, hc⟩⟩,
    hidden_port_load_product pair_related _ hc⟩

/-- The matrix version changes a real entry between the two opposite parity labels. -/
private theorem concrete_matrix_entry :
    parityMatrix (fun i => (x i).1) ((0, false), (1, false)) = true ∧
    parityMatrix (fun i => (y i).1) ((0, false), (1, false)) = false := by
  constructor
  · decide
  · simp [parityMatrix, parityList, x, y, movePorts]

/-- The undirected matrix instance has a genuine changed entry and opposite connectivity. -/
private theorem undirected_matrix_instance :
    parityUndirectedMatrix (fun i => (x i).1) ((0, false), (1, false)) = true ∧
    (∀ u v, Relation.ReflTransGen
      (fun a b => parityUndirectedMatrix (fun i => (y i).1) (a, b) = true) u v) := by
  refine ⟨?_, (parity_undirected_matrix_connected_iff _).2 answers_differ.2⟩
  simp [parityUndirectedMatrix, concrete_matrix_entry.1]

/-- The uniform degree supplies a nonzero operator-norm witness on this finite domain. -/
private theorem concrete_norm :
    (12 : ℝ) ≤ ‖relationMatrix (hiddenPortNeighbors (p := 3) (k := 3))‖ :=
  degree_le_relation_norm _ 12 hidden_port_degree

/-- The nine-vertex example lies in the size regime for the uniform lower bound. -/
private theorem concrete_vertex_factor :
    (9 : ℝ) * Real.sqrt 3 / 128 ≤ 3 * Real.sqrt 2 / 16 :=
  hidden_port_vertex_factor_le (p := 3) (k := 3) (by decide) (by decide)

#print axioms parity_matrix_strong_iff
#print axioms parity_matrix_query_lower_bound
#print axioms parity_undirected_matrix_query_lower_bound
#print axioms parity_list_query_lower_bound
#print axioms hidden_port_strong_iff
#print axioms hidden_port_oracle_injective
#print axioms hidden_port_degree
#print axioms hidden_port_load_product
#print axioms hidden_port_query_lower_bound
#print axioms hidden_port_vertex_factor_le
#print axioms concrete_list_counts
#print axioms concrete_norm
#print axioms connectivity_differs

end QatlibTests.GraphConnectivityRelationRegression
