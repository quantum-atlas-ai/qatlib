/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Atom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite expectations for the binomial graph measure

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r : ℕ} {p : unitInterval}

/-- Expectation written as a finite sum over actual simple graphs. -/
def mean (p : unitInterval) (f : SimpleGraph V → ℝ) :=
  ∑ G, atom p G * f G

omit [Fintype V] [DecidableEq V] in
/-- Every point mass is nonnegative. -/
theorem atom_nonneg (p : unitInterval) (G : SimpleGraph V) : 0 ≤ atom p G :=
  measureReal_nonneg

omit [DecidableEq V] in
/-- Measurability obtained from the injective edge-set representation. -/
theorem graph_measurable (S : Set (SimpleGraph V)) : MeasurableSet S := by
  rw [← edgeSet_injective.preimage_image S]
  exact measurable_edgeSet (Set.toFinite _).measurableSet

/-- A graph event has probability equal to the sum of its atoms. -/
theorem chance_sum (p : unitInterval) (S : Set (SimpleGraph V)) :
    chance p S = ∑ G ∈ Finset.univ.filter (fun G => G ∈ S), atom p G := by
  let F := Finset.univ.filter fun G => G ∈ S
  have he : S = ⋃ G ∈ F, {G} := by
    ext G
    simp [F]
  have hd : (↑F : Set (SimpleGraph V)).PairwiseDisjoint (fun G => ({G} : Set (SimpleGraph V))) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  unfold chance
  exact (congrArg (binomialRandom V p).real he).trans
    (measureReal_biUnion_finset hd (fun _ _ => graph_measurable _))

/-- Measuring an event and averaging its indicator agree. -/
theorem chance_mean (p : unitInterval) (S : Set (SimpleGraph V)) :
    chance p S = mean p (fun G => if G ∈ S then 1 else 0) := by
  rw [chance_sum,Finset.sum_filter,mean]
  simp only [mul_ite,mul_one,mul_zero]

/-- A normalization check on all labelled graphs, including p at the endpoints. -/
theorem atom_total (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval) :
    ∑ G : SimpleGraph V, atom p G = 1 := by
  have he := chance_sum p (Set.univ : Set (SimpleGraph V))
  simpa [chance,measureReal_def] using he.symm

/-- For a fair edge coin, probabilities are proportions of labelled graphs. -/
theorem fair_fraction (p : unitInterval) (hp : (p:ℝ) = 1/2) (S : Set (SimpleGraph V)) :
    chance p S = (S.ncard:ℝ)/(Fintype.card (SimpleGraph V):ℝ) := by
  rw [chance_sum]
  simp_rw [fun G => fair_graph G p hp]
  rw [Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,← Nat.card_coe_set_eq S,
    Nat.card_eq_fintype_card,mul_one_div]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
