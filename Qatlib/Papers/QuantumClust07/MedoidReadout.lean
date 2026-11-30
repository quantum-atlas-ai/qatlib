/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Distance queries for the quantized cluster median

[AimeurBrassardGambs2007], Section 3 and Algorithm 3
([ICML paper](https://icml.cc/Conferences/2007/proceedings/papers/518.pdf)).
The center is chosen from the cluster by minimizing the total dissimilarity
to its other members. For exact bounded integer dissimilarities, an unsigned
sum register preserves the ordering of candidate centers once its width
fits the largest score. Each row evaluation reads the other members once.
The minimum finder's probability and implementation are outside this model.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.QuantumClust07

variable {P : Type*} [DecidableEq P]

/-- The total dissimilarity from a candidate to the other points in its cluster. -/
def medoidScore (distance : P → P → ℕ) (cluster : Finset P) (candidate : P) : ℕ :=
  ∑ point ∈ cluster.erase candidate, distance candidate point

/-- A medoid is an actual member whose total dissimilarity is minimal in the cluster. -/
def IsMedoid (distance : P → P → ℕ) (cluster : Finset P) (candidate : P) : Prop :=
  candidate ∈ cluster ∧
    ∀ point ∈ cluster, medoidScore distance cluster candidate ≤ medoidScore distance cluster point

/-- Every nonempty cluster has a medoid without symmetry or metric assumptions. -/
theorem medoid_exists (distance : P → P → ℕ) (cluster : Finset P) (h : cluster.Nonempty) :
    ∃ point : P, IsMedoid distance cluster point := by
  obtain ⟨point, hp, hmin⟩ := Finset.exists_min_image cluster (medoidScore distance cluster) h
  exact ⟨point, hp, hmin⟩

/-- The unsigned register that sums the distance answers for one candidate. -/
def medoidScoreRegister (width : ℕ) (distance : P → P → ℕ) (cluster : Finset P) (candidate : P) :
    ZMod (2 ^ width) :=
  ∑ point ∈ cluster.erase candidate, (distance candidate point : ZMod (2 ^ width))

/-- The score of a member is bounded by the number of other members times the distance cap. -/
theorem medoid_score_le (distance : P → P → ℕ) (cluster : Finset P) (candidate : P)
    (hc : candidate ∈ cluster) (cap : ℕ) (hcap : ∀ i j, distance i j ≤ cap) :
    medoidScore distance cluster candidate ≤ (cluster.card - 1) * cap := by
  calc
    medoidScore distance cluster candidate ≤ ∑ _ ∈ cluster.erase candidate, cap :=
      Finset.sum_le_sum (fun point _ => hcap candidate point)
    _ = (cluster.card - 1) * cap := by simp [Finset.card_erase_of_mem hc]

/-- A register that fits the maximum score decodes to the exact, nonmodular sum. -/
theorem medoid_score_register_exact (width : ℕ) (distance : P → P → ℕ) (cluster : Finset P)
    (candidate : P) (hc : candidate ∈ cluster) (cap : ℕ) (hcap : ∀ i j, distance i j ≤ cap)
    (hwidth : (cluster.card - 1) * cap < 2 ^ width) :
    (medoidScoreRegister width distance cluster candidate).val =
      medoidScore distance cluster candidate := by
  have hscore := lt_of_le_of_lt (medoid_score_le distance cluster candidate hc cap hcap) hwidth
  unfold medoidScoreRegister
  rw [← Nat.cast_sum]
  exact ZMod.val_natCast_of_lt hscore

/-- Comparing decoded register values selects exactly the medoids at sufficient width. -/
theorem medoid_register_comparison_iff (width : ℕ) (distance : P → P → ℕ) (cluster : Finset P)
    (candidate : P) (hc : candidate ∈ cluster) (cap : ℕ) (hcap : ∀ i j, distance i j ≤ cap)
    (hwidth : (cluster.card - 1) * cap < 2 ^ width) :
    (∀ point ∈ cluster, (medoidScoreRegister width distance cluster candidate).val ≤
      (medoidScoreRegister width distance cluster point).val) ↔ IsMedoid distance cluster candidate :=
  ⟨fun h => ⟨hc, fun point hp => by
      rw [← medoid_score_register_exact width distance cluster candidate hc cap hcap hwidth,
        ← medoid_score_register_exact width distance cluster point hp cap hcap hwidth]
      exact h point hp⟩,
    fun h point hp => by
      rw [medoid_score_register_exact width distance cluster candidate hc cap hcap hwidth,
        medoid_score_register_exact width distance cluster point hp cap hcap hwidth]
      exact h.2 point hp⟩

/-- The exact pair queries used to compute the score of one candidate. -/
def distanceRowQueries (cluster : Finset P) (candidate : P) : Finset (P × P) :=
  (cluster.erase candidate).image (fun point => (candidate, point))

/-- Each row evaluation queries the dissimilarity to each other member once. -/
theorem distance_row_queries_card (cluster : Finset P) (candidate : P)
    (hc : candidate ∈ cluster) :
    (distanceRowQueries cluster candidate).card = cluster.card - 1 := by
  rw [distanceRowQueries, Finset.card_image_of_injective,
    Finset.card_erase_of_mem hc]
  exact fun _ _ h => congrArg Prod.snd h

/-- The distance-query cost of a list of score evaluations, counting repeated evaluations. -/
def distanceTraceCost (cluster : Finset P) (trace : List P) : ℕ :=
  (trace.map (fun candidate => (distanceRowQueries cluster candidate).card)).sum

/-- Any score-evaluation trace with valid candidates costs its length times the row cost. -/
theorem distance_trace_cost_eq (cluster : Finset P) (trace : List P)
    (htrace : ∀ candidate ∈ trace, candidate ∈ cluster) :
    distanceTraceCost cluster trace = trace.length * (cluster.card - 1) := by
  induction trace with
  | nil => simp [distanceTraceCost]
  | cons candidate tail ih =>
    have hc := htrace candidate (List.mem_cons_self)
    have ht : ∀ point ∈ tail, point ∈ cluster :=
      fun point hp => htrace point (List.mem_cons_of_mem candidate hp)
    change (distanceRowQueries cluster candidate).card + distanceTraceCost cluster tail =
      (tail.length + 1) * (cluster.card - 1)
    rw [distance_row_queries_card cluster candidate hc, ih ht, Nat.add_mul, one_mul, add_comm]

/-- Section 5's balanced-cluster update budget follows from a per-cluster
score-evaluation model of m√m for equally sized clusters. -/
theorem balanced_medoid_update_budget (groups members : ℝ) (hg : 0 < groups) :
    groups * (members * Real.sqrt members) =
      (groups * members) * Real.sqrt ((groups * members) / groups) := by
  have h : (groups * members) / groups = members := by field_simp
  rw [h, mul_assoc]

end Qatlib.Papers.QuantumClust07
