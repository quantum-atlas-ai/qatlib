/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Fixed-cardinality block assignments

Boolean labels are assigned locally to sites, with conflict edges and global label quotas.
The conflict and quota penalties generalize [ZhouAnLiu2026], Appendix G.1
([source](https://arxiv.org/html/2609.28888v1#A7.SS1)). Edge multiplicity is determined
by the supplied edge set. The exact-penalty result assumes a feasible witness and a bound on
the range of the additional cost.
-/

@[expose] public section

namespace Qatlib.Foundations.GraphModelMath.FixedBlocks

open scoped BigOperators

/-- One selection bit per site and label. -/
abbrev Assignment (V L : Type*) := V → L → Bool

/-- The integer indicator of a selected bit. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- Number of selected labels at the given site. -/
def occupancy {V L : Type*} [Fintype L] (x : Assignment V L) (v : V) : ℤ :=
  ∑ c, bit (x v c)

/-- Number of sites that select the given label. -/
def usage {V L : Type*} [Fintype V] (x : Assignment V L) (c : L) : ℤ :=
  ∑ v, bit (x v c)

/-- The assignment has the prescribed cardinality at each site. -/
def FixedCardinality {V L : Type*} [Fintype L] (k : V → ℕ) (x : Assignment V L) : Prop :=
  ∀ v, occupancy x v = k v

/-- No listed pair of sites selects a common label. -/
def ConflictFree {V L : Type*} (edges : Finset (V × V)) (x : Assignment V L) : Prop :=
  ∀ e ∈ edges, ∀ c, ¬ (x e.1 c = true ∧ x e.2 c = true)

/-- Each label is selected the prescribed number of times. -/
def MeetsQuota {V L : Type*} [Fintype V] (q : L → ℕ) (x : Assignment V L) : Prop :=
  ∀ c, usage x c = q c

/-- Feasibility requires site cardinality, edge exclusion, and label quotas. -/
def Feasible {V L : Type*} [Fintype V] [Fintype L] (k : V → ℕ) (edges : Finset (V × V))
    (q : L → ℕ) (x : Assignment V L) : Prop :=
  FixedCardinality k x ∧ ConflictFree edges x ∧ MeetsQuota q x

/-- Squared deviations from the prescribed site cardinalities. -/
def occupancyPenalty {V L : Type*} [Fintype V] [Fintype L] (k : V → ℕ)
    (x : Assignment V L) : ℤ := ∑ v, (occupancy x v - (k v : ℤ)) ^ 2

/-- Each shared label contributes one unit for each listed edge. -/
def conflictPenalty {V L : Type*} [Fintype L] (edges : Finset (V × V))
    (x : Assignment V L) : ℤ := ∑ e ∈ edges, ∑ c, bit (x e.1 c) * bit (x e.2 c)

/-- Squared deviations from the prescribed global label quotas. -/
def quotaPenalty {V L : Type*} [Fintype V] [Fintype L] (q : L → ℕ)
    (x : Assignment V L) : ℤ := ∑ c, (usage x c - (q c : ℤ)) ^ 2

/-- The sum of the cardinality, conflict, and quota penalties. -/
def penalty {V L : Type*} [Fintype V] [Fintype L] (k : V → ℕ) (edges : Finset (V × V))
    (q : L → ℕ) (x : Assignment V L) : ℤ :=
  occupancyPenalty k x + conflictPenalty edges x + quotaPenalty q x

/-- The underlying cost plus an integer multiple of the total constraint penalty. -/
def objective {V L : Type*} [Fintype V] [Fintype L] (k : V → ℕ) (edges : Finset (V × V))
    (q : L → ℕ) (cost : Assignment V L → ℤ) (weight : ℤ) (x : Assignment V L) : ℤ :=
  cost x + weight * penalty k edges q x

variable {V L : Type*} [Fintype V] [Fintype L]
variable (k : V → ℕ) (edges : Finset (V × V)) (q : L → ℕ) (x : Assignment V L)

/-- An occupation bit contributes a nonnegative integer. -/
theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> decide

/-- The cardinality penalty vanishes exactly when every site has its prescribed size. -/
theorem occupancy_penalty_eq_zero_iff : occupancyPenalty k x = 0 ↔ FixedCardinality k x := by
  unfold occupancyPenalty FixedCardinality
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

omit [Fintype V] in
/-- The conflict penalty vanishes exactly when no edge shares a selected label. -/
theorem conflict_penalty_eq_zero_iff : conflictPenalty edges x = 0 ↔ ConflictFree edges x := by
  unfold conflictPenalty ConflictFree
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => mul_nonneg (bit_nonneg _) (bit_nonneg _)))]
  refine forall_congr' (fun e => imp_congr_right (fun _ => ?_))
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_nonneg (bit_nonneg _) (bit_nonneg _))]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' (fun c => ?_)
  cases x e.1 c <;> cases x e.2 c <;> decide

/-- The quota penalty vanishes exactly when the label quotas hold. -/
theorem quota_penalty_eq_zero_iff : quotaPenalty q x = 0 ↔ MeetsQuota q x := by
  unfold quotaPenalty MeetsQuota
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

/-- Every assignment has nonnegative total penalty. -/
theorem penalty_nonneg : 0 ≤ penalty k edges q x := by
  unfold penalty occupancyPenalty conflictPenalty quotaPenalty
  exact add_nonneg (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      mul_nonneg (bit_nonneg _) (bit_nonneg _))))) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The zero set of the total penalty is exactly the feasible set. -/
theorem penalty_eq_zero_iff : penalty k edges q x = 0 ↔ Feasible k edges q x := by
  have ho : 0 ≤ occupancyPenalty k x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : 0 ≤ conflictPenalty edges x := Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => mul_nonneg (bit_nonneg _) (bit_nonneg _)))
  have hq : 0 ≤ quotaPenalty q x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold penalty Feasible
  rw [← occupancy_penalty_eq_zero_iff, ← conflict_penalty_eq_zero_iff, ← quota_penalty_eq_zero_iff]
  omega

/-- A weight larger than the cost range makes every penalized minimizer feasible. -/
theorem feasible_of_objective_minimum (cost : Assignment V L → ℤ) (weight lower upper : ℤ)
    (hcost : ∀ y, lower ≤ cost y ∧ cost y ≤ upper) (hweight : upper - lower < weight)
    {witness : Assignment V L} (hwitness : Feasible k edges q witness)
    (hmin : ∀ y, objective k edges q cost weight x ≤ objective k edges q cost weight y) :
    Feasible k edges q x := by
  by_contra hx
  have hne : penalty k edges q x ≠ 0 := fun h => hx ((penalty_eq_zero_iff k edges q x).mp h)
  have hp := penalty_nonneg k edges q x
  have hpos : 0 ≤ weight := by have := hcost x; omega
  have hmul : weight ≤ weight * penalty k edges q x := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ penalty k edges q x by omega) hpos
  have h := hmin witness
  simp only [objective, (penalty_eq_zero_iff k edges q witness).mpr hwitness, mul_zero,
    add_zero] at h
  have := (hcost x).1
  have := (hcost witness).2
  omega

/-- Penalized minimizers are precisely the feasible minimizers of the original cost. -/
theorem objective_minimum_iff (cost : Assignment V L → ℤ) (weight lower upper : ℤ)
    (hcost : ∀ y, lower ≤ cost y ∧ cost y ≤ upper) (hweight : upper - lower < weight)
    (hwitness : ∃ y, Feasible k edges q y) :
    (∀ y, objective k edges q cost weight x ≤ objective k edges q cost weight y) ↔
      Feasible k edges q x ∧ ∀ y, Feasible k edges q y → cost x ≤ cost y := by
  obtain ⟨witness, hw⟩ := hwitness
  constructor
  · intro hmin
    have hx := feasible_of_objective_minimum k edges q x cost weight lower upper hcost hweight hw hmin
    refine ⟨hx, fun y hy => ?_⟩
    simpa [objective, (penalty_eq_zero_iff k edges q x).mpr hx,
      (penalty_eq_zero_iff k edges q y).mpr hy] using hmin y
  · rintro ⟨hx, hmin⟩ y
    simp only [objective, (penalty_eq_zero_iff k edges q x).mpr hx, mul_zero, add_zero]
    by_cases hy : Feasible k edges q y
    · simpa [(penalty_eq_zero_iff k edges q y).mpr hy] using hmin y hy
    · have hne : penalty k edges q y ≠ 0 := fun h => hy ((penalty_eq_zero_iff k edges q y).mp h)
      have hp := penalty_nonneg k edges q y
      have hpos : 0 ≤ weight := by have := hcost x; omega
      have hmul : weight ≤ weight * penalty k edges q y := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ penalty k edges q y by omega) hpos
      have := (hcost x).2
      have := (hcost y).1
      omega

end Qatlib.Foundations.GraphModelMath.FixedBlocks
