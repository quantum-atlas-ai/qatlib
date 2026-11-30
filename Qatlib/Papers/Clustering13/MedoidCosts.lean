/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Distance queries and the k-medoids objective

We formalize the distance input of [AimeurBrassardGambs2013], Figure 4, the
sum oracle of Figure 7, and the one-iteration objective and centre-update costs of
Lemma 1 and Theorem 5 ([DOI](https://doi.org/10.1007/s10994-012-5316-5)).
For the cost comparison, one sum-oracle application charges one distance query per
member. The comparison of balanced and unbalanced clusters concerns the centre-update
stage. Distance-oracle construction, the Dürr–Høyer success and query guarantee, and
computational costs other than oracle calls are separate inputs.
-/

namespace Qatlib.Papers.Clustering13

open scoped BigOperators

/-- The addressed distance query adds an encoded distance to the answer register. -/
def distanceQuery {I D : Type*} [AddGroup D] (d : I → I → D) : I × I × D ≃ I × I × D where
  toFun s := (s.1, s.2.1, s.2.2 + d s.1 s.2.1)
  invFun s := (s.1, s.2.1, s.2.2 - d s.1 s.2.1)
  left_inv s := by rcases s with ⟨x, y, a⟩; simp
  right_inv s := by rcases s with ⟨x, y, a⟩; simp

/-- The sum oracle visits each listed data point once with the same candidate address. -/
def sumQuery {I D : Type*} [AddGroup D] (d : I → I → D) (x : I) (members : List I)
    (answer : D) : D :=
  members.foldl (fun a y => (distanceQuery d (x, y, a)).2.2) answer

/-- The accumulator of Figure 7 is shifted by the sum of distances to the listed members. -/
theorem sum_query_eq {I D : Type*} [AddGroup D] (d : I → I → D) (x : I)
    (members : List I) (answer : D) :
    sumQuery d x members answer = answer + (members.map (d x)).sum := by
  induction members generalizing answer with
  | nil => simp [sumQuery]
  | cons y ys ih =>
    change sumQuery d x ys (answer + d x y) = answer + (d x y + (ys.map (d x)).sum)
    rw [ih, add_assoc]

/-- The total distance to a centre over the members of a cluster. -/
def centreCost {I : Type*} (d : I → I → ℝ) (members : Finset I) (centre : I) : ℝ :=
  ∑ x ∈ members, d x centre

/-- The objective in equation (5), grouping data points by the assignment. -/
def clusteringCost {I : Type*} [Fintype I] {k : ℕ} (d : I → I → ℝ)
    (assignment : I → Fin k) (centres : Fin k → I) : ℝ :=
  ∑ j, centreCost d (Finset.univ.filter (fun x => assignment x = j)) (centres j)

/-- Summing over clusters counts each point exactly once with its assigned centre. -/
theorem clustering_cost_eq_sum {I : Type*} [Fintype I] {k : ℕ} (d : I → I → ℝ)
    (assignment : I → Fin k) (centres : Fin k → I) :
    clusteringCost d assignment centres = ∑ x, d x (centres (assignment x)) := by
  classical
  unfold clusteringCost centreCost
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- An exact nearest-centre reassignment followed by exact medoid updates cannot increase
the objective. Empty clusters may keep their old centres. -/
theorem iteration_cost_le {I : Type*} [Fintype I] {k : ℕ} (d : I → I → ℝ)
    (oldAssignment newAssignment : I → Fin k) (oldCentres newCentres : Fin k → I)
    (hnearest : ∀ x j, d x (oldCentres (newAssignment x)) ≤ d x (oldCentres j))
    (hmedoids : ∀ j,
      centreCost d (Finset.univ.filter (fun x => newAssignment x = j)) (newCentres j) ≤
        centreCost d (Finset.univ.filter (fun x => newAssignment x = j)) (oldCentres j)) :
    clusteringCost d newAssignment newCentres ≤ clusteringCost d oldAssignment oldCentres := by
  calc
    _ ≤ clusteringCost d newAssignment oldCentres := Finset.sum_le_sum (fun j _ => hmedoids j)
    _ ≤ _ := by
      rw [clustering_cost_eq_sum, clustering_cost_eq_sum]
      exact Finset.sum_le_sum (fun x _ => hnearest x (oldAssignment x))

/-- Lemma 1's query composition charges the cluster size for each sum-oracle call.
The square-root bound on the number of applications is a minimum-finding premise. -/
theorem medoid_query_bound (size calls factor : ℝ) (hs : 0 ≤ size)
    (hsearch : calls ≤ factor * Real.sqrt size) :
    size * calls ≤ factor * (size * Real.sqrt size) := by
  calc
    _ ≤ size * (factor * Real.sqrt size) := mul_le_mul_of_nonneg_left hsearch hs
    _ = _ := by ring

/-- For any nonnegative cluster sizes, the classical quadratic centre-update cost dominates
the quantum centre-update expression multiplied by the square root of the mean size.
The argument includes unbalanced clusters and empty clusters. -/
theorem centre_update_gain {k : ℕ} (size : Fin k → ℝ) (hk : 0 < k)
    (hs : ∀ j, 0 ≤ size j) :
    Real.sqrt ((∑ j, size j) / k) * (∑ j, size j * Real.sqrt (size j)) ≤
      ∑ j, (size j) ^ 2 := by
  let n := ∑ j, size j
  let classicalCost := ∑ j, (size j) ^ 2
  let quantumCost := ∑ j, size j * Real.sqrt (size j)
  have hn : 0 ≤ n := Finset.sum_nonneg (fun j _ => hs j)
  have hc : 0 ≤ classicalCost := Finset.sum_nonneg (fun j _ => sq_nonneg (size j))
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hsizes : n ^ 2 ≤ (k : ℝ) * classicalCost := by
    simpa [n, classicalCost, mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ size (fun _ => (1 : ℝ))
  have hcost : quantumCost ^ 2 ≤ classicalCost * n := by
    simpa [quantumCost, classicalCost, n, Real.sq_sqrt (hs _)] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ size (fun j => Real.sqrt (size j))
  have havg : 0 ≤ n / k := div_nonneg hn hkr.le
  have hmean : n / k * n ≤ classicalCost := by
    rw [show n / k * n = n ^ 2 / k by ring, div_le_iff₀ hkr]
    simpa [mul_comm] using hsizes
  apply le_of_sq_le_sq _ hc
  change (Real.sqrt (n / k) * quantumCost) ^ 2 ≤ classicalCost ^ 2
  calc
    _ = n / k * quantumCost ^ 2 := by rw [mul_pow, Real.sq_sqrt havg]
    _ ≤ n / k * (classicalCost * n) := mul_le_mul_of_nonneg_left hcost havg
    _ = classicalCost * (n / k * n) := by ring
    _ ≤ classicalCost * classicalCost := mul_le_mul_of_nonneg_left hmean hc
    _ = _ := by ring

/-- Turning the distance-query bound into a time bound also charges the unmodeled work.
The conversion from actual evaluations to time is supplied explicitly. -/
theorem time_le_of_query_budget (queries budget callTime otherTime elapsed : ℝ)
    (hqueries : queries ≤ budget) (hcall : 0 ≤ callTime)
    (htime : elapsed ≤ queries * callTime + otherTime) :
    elapsed ≤ budget * callTime + otherTime :=
  htime.trans (add_le_add (mul_le_mul_of_nonneg_right hqueries hcall) le_rfl)

end Qatlib.Papers.Clustering13
