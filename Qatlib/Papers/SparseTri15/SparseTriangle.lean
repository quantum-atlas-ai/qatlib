/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Discrete.Access.GraphQuery.TriangleModels.TriangleOracles
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Query bounds for sparse triangle finding

We use the canonical unordered edge addresses and triangle witnesses from
`Qatlib.Foundations.GraphQuery.TriangleModels`. The degree promise, marked-set
reduction, and query exponents follow [LeGallNakajima2015], Sections 2.1 and 3
([arXiv:1507.06878v1](https://arxiv.org/abs/1507.06878v1)).
The cost statements are at the level of real-valued query bounds. Counting accuracy, coherent
search and walk compilation, and the hypotheses needed to realize the walk parameters on
finite vertex sets are external to these bounds.
-/

namespace Qatlib.Papers.SparseTri15

open Qatlib.Foundations.GraphQuery.TriangleModels
open scoped BigOperators

/-- The basis-label action of the graph oracle, keeping the address and workspace unchanged. -/
def edgeQuery {n : ℕ} {W : Type*} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (state : Edge n × Bool × W) : Edge n × Bool × W :=
  (state.1, (state.2.1 ^^ adjacencyBits G state.1), state.2.2)

/-- The graph-oracle action is its own inverse on basis labels. -/
theorem edge_query_involutive {n : ℕ} {W : Type*} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Function.Involutive (edgeQuery (W := W) G) := by
  rintro ⟨e, b, w⟩
  cases h : adjacencyBits G e <;> cases b <;> simp [edgeQuery, h]

/-- The high set consists of the vertices whose estimated degree reaches the threshold. -/
noncomputable def highVertices {n : ℕ} (estimate : Fin n → ℝ) (threshold : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => threshold ≤ estimate v)

/-- An accurate estimate puts each high selection above the paper's lower degree cutoff,
and each remaining vertex below its upper cutoff. -/
theorem high_low_degree_bounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (estimate : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (haccuracy : ∀ v, |estimate v - (G.degree v : ℝ)| ≤ t / 100) (v : Fin n) :
    (v ∈ highVertices estimate t → (9 / 10 : ℝ) * t ≤ G.degree v) ∧
      (v ∉ highVertices estimate t → (G.degree v : ℝ) ≤ (11 / 10 : ℝ) * t) := by
  have h := abs_le.mp (haccuracy v)
  have hδ : t / 100 ≤ t / 10 := by linarith only [ht]
  simp only [highVertices, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  exact ⟨by intro hv; linarith only [hv, h.1, h.2, hδ],
    by intro hv; linarith only [hv, h.1, h.2, hδ]⟩

/-- The handshake lemma bounds the number of high vertices by twice the edge count divided
by the high-degree cutoff. -/
theorem high_card_mul_cutoff_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (high : Finset (Fin n)) (cutoff : ℝ)
    (hdegree : ∀ v ∈ high, cutoff ≤ G.degree v) :
    (high.card : ℝ) * cutoff ≤ 2 * (G.edgeFinset.card : ℝ) := by
  calc
    _ = ∑ _v ∈ high, cutoff := by simp
    _ ≤ ∑ v ∈ high, (G.degree v : ℝ) := Finset.sum_le_sum hdegree
    _ ≤ ∑ v : Fin n, (G.degree v : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Every accepted triangle occurs in one of the four subproblems indexed by its number of
high vertices. -/
theorem triangle_iff_has_high_count {n : ℕ} (input : Edge n → Bool) (high : Finset (Fin n)) :
    (∃ t, AdjacencyTriangle input t) ↔
      ∃ k : Fin 4, ∃ t, AdjacencyTriangle input t ∧ (t.vertices ∩ high).card = k.val := by
  constructor
  · rintro ⟨t, ht⟩
    have hcard := Finset.card_le_card (Finset.inter_subset_left (s₁ := t.vertices) (s₂ := high))
    rw [t.vertices_card] at hcard
    exact ⟨⟨_, Nat.lt_succ_of_le hcard⟩, t, ht, rfl⟩
  · rintro ⟨_, t, ht, _⟩
    exact ⟨t, ht⟩

/-- Section 2.1's Johnson walk expression for subset size, marked fraction, setup, update and
checking costs, with polylogarithmic factors suppressed. -/
noncomputable def johnsonCost (r ε setup update check : ℝ) : ℝ :=
  setup + (Real.sqrt r * update + check) / Real.sqrt ε

/-- A lower bound on the marked fraction gives an upper bound on the walk expression, for
nonnegative update and checking costs. The quantum walk search bound is used as a premise
on the actual query count. -/
theorem johnson_cost_le_of_marked_fraction
    (r ε lower setup update check queries : ℝ) (hε : 0 < lower) (hmark : lower ≤ ε)
    (hu : 0 ≤ update) (hc : 0 ≤ check) (hqueries : queries ≤ johnsonCost r ε setup update check) :
    queries ≤ johnsonCost r lower setup update check := by
  apply hqueries.trans
  unfold johnsonCost
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hε) (Real.sqrt_le_sqrt hmark)

/-- The amplified edge-and-vertex search gives the cost in Proposition 3.7 when the high set
size is at most `κ * m / threshold`. The two Grover costs and the amplification factor are
supplied by the caller. -/
theorem amplified_edge_search_le (n m high threshold κ queries : ℝ)
    (hm : 0 < m) (hhigh : high ≤ κ * m / threshold)
    (hqueries : queries ≤ Real.sqrt m * (n / Real.sqrt m + Real.sqrt high)) :
    queries ≤ n + Real.sqrt (κ * m ^ 2 / threshold) := by
  have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  calc
    queries ≤ Real.sqrt m * (n / Real.sqrt m + Real.sqrt high) := hqueries
    _ = n + Real.sqrt m * Real.sqrt high := by
      rw [mul_add, show Real.sqrt m * (n / Real.sqrt m) = n by field_simp]
    _ ≤ n + Real.sqrt m * Real.sqrt (κ * m / threshold) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhigh) (Real.sqrt_nonneg m))
    _ = _ := by
      rw [← Real.sqrt_mul hm.le]
      rw [show m * (κ * m / threshold) = κ * m ^ 2 / threshold by ring]

/-- Searching the entire vertex set removes the degree threshold and gives the bound
used in the sparsest regime of Theorem 1. The positive edge-count case takes the
amplified search cost as a premise. -/
theorem all_vertex_search_le (n m queries : ℝ) (hm : 0 < m)
    (hqueries : queries ≤ Real.sqrt m * (n / Real.sqrt m + Real.sqrt n)) :
    queries ≤ n + Real.sqrt (n * m) := by
  have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  apply hqueries.trans
  rw [mul_add, show Real.sqrt m * (n / Real.sqrt m) = n by field_simp,
    ← Real.sqrt_mul hm.le, mul_comm m n]

/-- Exponents of all terms of Proposition 3.2, with `m = n ^ density`. -/
noncomputable def lowWalkExponents (density d a b k : ℝ) : List ℝ :=
  [1, k / 2 + density / 2, a + d / 2 + k - 1 / 2, 1 / 2 + d / 2 + k - a / 2,
    3 / 2 + k / 2 - a, 1 + b + d / 2 - a, 3 / 2 - b / 2, 3 / 2 - k / 2]

/-- Exponents of all terms of Proposition 3.3, with one high vertex. -/
noncomputable def oneHighExponents (density d a b k : ℝ) : List ℝ :=
  [1, k / 2 + density / 2, a + d + k - density / 2, 1 + d + k - a / 2 - density / 2,
    1 + k / 2 - a - d / 2 + density / 2, 1 + b - a - d / 2 + density / 2,
    1 - b / 2 - d / 2 + density / 2, 1 - d / 2 - k / 2 + density / 2]

/-- Exponents of all terms of Proposition 3.4, with two high vertices. -/
noncomputable def twoHighExponents (density d a b k : ℝ) : List ℝ :=
  [1, k / 2 + density / 2, a + k, k - a / 2 - d + density,
    1 / 2 + k / 2 - a - d + density, b - a - d / 2 + density,
    1 / 2 - b / 2 - d + density, 1 / 2 - d - k / 2 + density]

/-- The exponent list for the two search procedures in Propositions 3.6 and 3.7, together
with the classification cost in Proposition 3.1. -/
noncomputable def sparseExponents (density d b : ℝ) : List ℝ :=
  [1 + density / 2 - d, b + d / 2, 3 / 2 - b / 2, 1 / 2 + d, 1, density - d / 2]

/-- Theorem 1's first polylogarithmic regime bounds every term of the chosen algorithm. -/
theorem sparse_exponents_le_first (l : ℝ) (hl : 7 / 6 ≤ l) (hu : l ≤ 7 / 5) :
    ∀ e ∈ sparseExponents l (3 * l / 7) (1 - l / 7), e ≤ 1 + l / 14 := by
  intro e he
  simp only [sparseExponents, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- Theorem 1's second polylogarithmic regime uses the same procedures with different tuning. -/
theorem sparse_exponents_le_second (l : ℝ) (hl : 7 / 5 ≤ l) (_hu : l ≤ 3 / 2) :
    ∀ e ∈ sparseExponents l (2 * l / 3 - 1 / 3) (8 / 3 - 4 * l / 3),
      e ≤ 1 / 6 + 2 * l / 3 := by
  intro e he
  simp only [sparseExponents, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- The exponent list for the intermediate regime of Theorem 1, including the setup terms
of Propositions 3.3 and 3.4 and the high-only search of Proposition 3.5. -/
noncomputable def intermediateExponents (l : ℝ) : List ℝ :=
  let d := 4 / 15 + 4 * l / 15
  let b := 22 / 15 - 8 * l / 15
  [1 + l / 2 - d, (l - d) * (5 / 4), b + d / 2, 3 / 2 - b / 2, 1 / 2 + d] ++
    oneHighExponents l d (3 / 10 + 3 * l / 10) (1 / 5 + l / 5) (1 / 5 + l / 5) ++
    twoHighExponents l d (23 * l / 15 - 59 / 30) (14 * l / 15 - 16 / 15) (14 * l / 15 - 16 / 15)

/-- Every exponent in the intermediate-regime cost is bounded by the stated exponent. -/
theorem intermediate_exponents_le (l : ℝ) (hl : 3 / 2 ≤ l) (hu : l ≤ 13 / 8) :
    ∀ e ∈ intermediateExponents l, e ≤ 23 / 30 + 4 * l / 15 := by
  intro e he
  simp only [intermediateExponents, oneHighExponents, twoHighExponents, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- The exponent list for the densest regime of Theorem 1, with the two-walk low search and
all three high-containing search cases. -/
noncomputable def denseExponents (l : ℝ) : List ℝ :=
  let d := 4 * l / 5 - 3 / 5
  [1 + l / 2 - d, (l - d) * (5 / 4)] ++
    lowWalkExponents l d (3 / 4) (31 / 30 - 4 * l / 15) (31 / 30 - 4 * l / 15) ++
    oneHighExponents l d (19 / 20 - l / 10) (19 / 30 - l / 15) (19 / 30 - l / 15) ++
    twoHighExponents l d (3 * l / 5 - 9 / 20) (7 / 30 + 2 * l / 15) (7 / 30 + 2 * l / 15)

/-- The densest-regime bound yields the exponent `5 / 4` at density two. -/
theorem dense_exponents_le (l : ℝ) (hl : 13 / 8 ≤ l) (hu : l ≤ 2) :
    ∀ e ∈ denseExponents l, e ≤ 59 / 60 + 2 * l / 15 := by
  intro e he
  simp only [denseExponents, lowWalkExponents, oneHighExponents, twoHighExponents,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> linarith

/-- Given a query bound by a sum of the paper's monomials times a common nonnegative
overhead, upper bounds on the exponents yield the advertised leading monomial. -/
theorem queries_le_of_exponent_bounds (n overhead queries target : ℝ) (terms : List ℝ)
    (hn : 1 ≤ n) (ho : 0 ≤ overhead)
    (hbound : queries ≤ overhead * (terms.map (fun e => n ^ e)).sum)
    (hterms : ∀ e ∈ terms, e ≤ target) :
    queries ≤ overhead * terms.length * n ^ target := by
  have hsum : (terms.map (fun e => n ^ e)).sum ≤ terms.length * n ^ target := by
    clear hbound
    induction terms with
    | nil => simp
    | cons e terms ih =>
      have he := Real.rpow_le_rpow_of_exponent_le hn (hterms e (by simp))
      have ht := ih (fun t ht => hterms t (by simp [ht]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm (↑terms.length * n ^ target)]
      exact add_le_add he ht
  simpa only [mul_assoc] using hbound.trans (mul_le_mul_of_nonneg_left hsum ho)

/-- The two search factors in the proof of Proposition 3.1 of [LeGallNakajima2015]
give the square-root dependence on the edge count. The search estimates and
their suppressed factors are supplied separately by the algorithm analysis. -/
theorem degree_partition_search_factors (n m d : ℝ) (hn : 0 < n) :
    Real.sqrt (n * (m / n ^ d)) * Real.sqrt (n / n ^ d) =
      n ^ ((1 : ℝ) - d) * Real.sqrt m := by
  have hnonneg : 0 ≤ n / n ^ d := div_nonneg hn.le (Real.rpow_nonneg hn.le _)
  calc
    _ = Real.sqrt (n / n ^ d) * Real.sqrt m * Real.sqrt (n / n ^ d) := by
      rw [show n * (m / n ^ d) = (n / n ^ d) * m by ring, Real.sqrt_mul hnonneg]
    _ = Real.sqrt (n / n ^ d) ^ 2 * Real.sqrt m := by ring
    _ = _ := by rw [Real.sq_sqrt hnonneg, Real.rpow_sub hn, Real.rpow_one]

end Qatlib.Papers.SparseTri15
