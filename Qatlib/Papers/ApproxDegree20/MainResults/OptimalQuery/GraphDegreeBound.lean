/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery.AttainedCost
public import Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery.SimpleGraphProperties
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeBounds.Lemma26F2DegreeLeDegreeDegr
import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-!
# From mod-two degree to queries for monotone graph properties

Section 5 of [AaronsonBenDavidKothariRaoTal2020] derives Theorem 5 from
Theorem 3, Lemma 26, and the quadratic mod-two degree lower bound attributed
to Dodis and Khanna (Theorem 25). The last result is the explicit hypothesis
of the graph-family comparison. The quantum cost is the actual optimal cost
for deciding the property using the off-diagonal edge bits.
-/

set_option autoImplicit false

open Filter
open Qatlib.Papers.ApproxDegree20.MainResults.Definitions
open Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod.BooleanQueryMinimumDefs
open Qatlib.Concepts.QueryComplexity.DegreeBounds
open Qatlib.Concepts.QueryComplexity.TriangleDegreeBounds

namespace Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery

/-- Reading a specified coordinate costs at most one query, regardless of the
number of Boolean coordinates. -/
theorem coordinate_projection_quantum_cost_le_one {I : Type} [Fintype I] [DecidableEq I]
    (i : I) : quantumQueryCost (fun x : I → Bool => x i) ≤ 1 := by
  classical
  let E : Finset ((I × Bool) × (I → Bool)) := Finset.univ.filter (fun p => p.2 i)
  rw [quantumQueryCost_eq_sInf]
  apply Nat.sInf_le
  refine ⟨I → Bool, inferInstance, inferInstance, Reader.round i i,
    Ket ((i,false),fun _ => false), E, Reader.round_unitary i i, normalized_ket _, ?_, rfl⟩
  intro x
  rw [Reader.round_run i i x _ rfl, basis_probability]
  cases hx : x i <;> norm_num [E, hx]

/-- The legacy monotonicity predicate admits a single-edge projection with a
one-query algorithm; the source's invariance condition rejects it. -/
theorem fixed_edge_scope_witness :
    MonotoneGraphProperty fixedEdgeProjection ∧
      ¬RelabelInvariant (fun G => fixedEdgeProjection (legacyGraphInput G)) ∧
      quantumQueryCost fixedEdgeProjection ≤ 1 :=
  ⟨fixed_edge_projection_legacy, fixed_edge_projection_not_invariant,
    coordinate_projection_quantum_cost_le_one _⟩

/-- The exact mod-two degree of any total Boolean function is bounded by a
universal constant times the square of its minimum quantum query count. -/
theorem mod_two_degree_le_quantum_cost_sq {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (gf2Degree f : ℝ) ≤ (6 * (3 + 2 * Real.sqrt 2)) ^ 2 * (quantumQueryCost f : ℝ) ^ 2 :=
  (Nat.cast_le.mpr (lemma26F2DegreeLeDegree (Fin m) f)).trans
    (degree_le_optimal_quantum_cost_sq f)

/-- Quantitative transfer of a lower bound on the mod-two degree of a simple
graph property to the optimum query cost on its unordered edge coordinates. -/
theorem graph_query_cost_of_degree_floor {n : ℕ} (P : SimpleMonotoneGraphProperty n)
    {c : ℝ} (hc : 0 ≤ c) (hdegree : c * (n : ℝ) ^ 2 ≤ gf2Degree P.queryFunction) :
    Real.sqrt c * (n : ℝ) ≤ 6 * (3 + 2 * Real.sqrt 2) * (quantumQueryCost P.queryFunction : ℝ) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hc]
  exact hdegree.trans (mod_two_degree_le_quantum_cost_sq P.queryFunction)

/-- For a family of nontrivial monotone, relabelling-invariant properties on
simple graphs, the cited quadratic mod-two degree bound implies a linear
quantum query lower bound. The index shift covers every size with at least two vertices. -/
theorem graph_vertex_count_is_big_o_query_cost
    (P : (k : ℕ) → SimpleMonotoneGraphProperty (k + 2)) {c : ℝ} (hc : 0 < c)
    (hdegree : ∀ᶠ k : ℕ in atTop,
      c * ((k + 2 : ℕ) : ℝ) ^ 2 ≤ gf2Degree (P k).queryFunction) :
    Asymptotics.IsBigO atTop (fun k : ℕ => ((k + 2 : ℕ) : ℝ))
      (fun k => (quantumQueryCost (P k).queryFunction : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (6 * (3 + 2 * Real.sqrt 2) / Real.sqrt c)
  filter_upwards [hdegree] with k hk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h := graph_query_cost_of_degree_floor (P k) hc.le hk
  calc
    ((k + 2 : ℕ) : ℝ) ≤ (6 * (3 + 2 * Real.sqrt 2) * (quantumQueryCost (P k).queryFunction : ℝ))
        / Real.sqrt c := (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr (by simpa only [mul_comm] using h)
    _ = _ := by ring

end Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
