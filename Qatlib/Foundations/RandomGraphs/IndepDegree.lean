/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Independent-set degree sums in the binomial graph model

The random edge law takes independent Bernoulli choices over the nonloop
unordered pairs. For each realized simple graph an independent vertex set's
degree sum counts its crossing edges exactly once. This gives the deterministic
ceiling for all tail estimates. Conditioning on independence and a uniform
concentration bound are separate steps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

namespace Qatlib.Foundations.RandomGraphs

variable {V : Type*}

/-- The binomial random graph law on subsets of the nonloop unordered pairs. -/
noncomputable def binomialGraphEdges (V : Type*) (p : I) : Measure (Set (Sym2 V)) :=
  setBernoulli Sym2.diagSetᶜ p

/-- At parameter zero the edge law gives the empty graph with certainty. -/
theorem binomialGraphEdges_zero (V : Type*) :
    binomialGraphEdges V 0 = Measure.dirac ∅ :=
  setBernoulli_zero _

/-- The point mass of a graph is determined by its present and absent nonloop edges. -/
theorem binomialGraphEdges_real_singleton [Finite V] (p : I) (G : SimpleGraph V) :
    (binomialGraphEdges V p).real {G.edgeSet} =
      (p : ℝ) ^ G.edgeSet.ncard * (1 - p : ℝ) ^ (Sym2.diagSetᶜ \ G.edgeSet).ncard :=
  setBernoulli_real_singleton p G.edgeSet_subset_compl_diagSet (Set.toFinite _)

/-- The total edge count has the exact binomial mass function. -/
theorem binomialGraphEdges_count_mass [Finite V] (p : I) (k : ℕ) :
    ((binomialGraphEdges V p).map Set.ncard).real {k} =
      ((Sym2.diagSetᶜ : Set (Sym2 V)).ncard.choose k) *
        (p : ℝ) ^ k * (1 - p : ℝ) ^ ((Sym2.diagSetᶜ : Set (Sym2 V)).ncard - k) :=
  map_ncard_setBernoulli_real_singleton (Set.toFinite _) p k

variable [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sum of degrees at the chosen vertices. -/
def incidentDegree (s : Finset V) : ℕ :=
  ∑ v ∈ s, G.degree v

/-- The neighbors of a member of an independent set lie outside the set. -/
theorem neighborFinset_subset_compl_of_independent {s : Finset V}
    (hs : G.IsIndepSet (s : Set V)) {v : V} (hv : v ∈ s) :
    G.neighborFinset v ⊆ sᶜ := by
  intro w hw
  have hadj := (G.mem_neighborFinset v w).mp hw
  apply Finset.mem_compl.mpr
  intro hw'
  exact (G.isIndepSet_iff.mp hs) hv hw' hadj.ne hadj

/-- Each crossing edge of an independent set contributes exactly one to its degree sum. -/
theorem incidentDegree_eq_crossing_edges {s : Finset V} (hs : G.IsIndepSet (s : Set V)) :
    incidentDegree G s = (G.between (s : Set V) ((sᶜ : Finset V) : Set V)).edgeFinset.card := by
  let H := G.between (s : Set V) ((sᶜ : Finset V) : Set V)
  have hH : H.IsBipartiteWith (s : Set V) ((sᶜ : Finset V) : Set V) := by
    apply SimpleGraph.between_isBipartiteWith
    exact Set.disjoint_left.mpr fun _ hv hvc => (Finset.mem_compl.mp hvc) hv
  calc
    incidentDegree G s = ∑ v ∈ s, H.degree v := by
      unfold incidentDegree
      apply Finset.sum_congr rfl
      intro v hv
      simp only [SimpleGraph.degree]
      congr 1
      apply Finset.ext
      intro w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hadj
        have hw := neighborFinset_subset_compl_of_independent G hs hv
          ((G.mem_neighborFinset v w).mpr hadj)
        exact ⟨hadj, Or.inl ⟨hv, hw⟩⟩
      · exact fun hadj => hadj.1
    _ = H.edgeFinset.card := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hH

/-- The degree sum cannot exceed the number of possible crossing edges. -/
theorem incidentDegree_le_crossing_capacity {s : Finset V} (hs : G.IsIndepSet (s : Set V)) :
    incidentDegree G s ≤ s.card * (Fintype.card V - s.card) := by
  unfold incidentDegree
  calc
    (∑ v ∈ s, G.degree v) ≤ ∑ _v ∈ s, (sᶜ : Finset V).card := by
      apply Finset.sum_le_sum
      intro v hv
      exact Finset.card_le_card (neighborFinset_subset_compl_of_independent G hs hv)
    _ = s.card * (Fintype.card V - s.card) := by simp [Finset.card_compl]

end Qatlib.Foundations.RandomGraphs
