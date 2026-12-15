/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Statistics.CopyDecision.BeliefPlanner.FiniteBeliefBellman

/-!
# Projected value tables and operation charges

Each offline table row uses exact observation probabilities and rounds
the resulting posterior before reading the previous value layer. The
online value evaluation rounds a given belief once and reads its row.
Absolute error accounts for each use of the grid; operation charges
keep finite-library and grid costs explicit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Qatlib.Concepts.CopyDecision.BeliefPlanner

variable {S D A O G : Type*} [Fintype S] [Fintype D] [Nonempty D] [Fintype A] [Fintype O]

/-- A selected grid with a certified ℓ¹ covering bound for its projection. -/
structure BeliefGrid (S G : Type*) [Fintype S] where
  point : G → Belief S
  round : Belief S → G
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  cover : ∀ b, massDist ((point (round b)).weight) b.weight ≤ radius

/-- The exact recurrence evaluated on a grid table. Each outcome uses
its exact probability and the rounded posterior of the current grid point. -/
def table (M : StaticModel S D A O) (grid : BeliefGrid S G) : ℕ → G → ℝ
  | 0, i => stopCost M (grid.point i).weight
  | n + 1, i =>
    let b := grid.point i
    minCost fun
      | none => stopCost M b.weight
      | some a => linearCost (M.measurementCost a) b.weight +
          ∑ o, obsProb M a o b * table M grid n (grid.round (posterior M a o b))

/-- One projection and one table lookup evaluate the online value. -/
def onlineValue (M : StaticModel S D A O) (grid : BeliefGrid S G) (n : ℕ) (b : Belief S) : ℝ :=
  table M grid n (grid.round b)

/-- Each offline backward step is charged the previous horizon's sensitivity. -/
def roundingError (ρ T C : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => roundingError ρ T C n + (T + (n : ℝ) * C) * ρ

/-- The accumulated projection bound is nonnegative for valid radii and losses. -/
theorem roundingError_nonneg {ρ T C : ℝ} (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (n : ℕ) : 0 ≤ roundingError ρ T C n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [roundingError]
    exact add_nonneg ih (mul_nonneg (add_nonneg hT (mul_nonneg (Nat.cast_nonneg n) hC)) hρ)

/-- Closed expression for the accumulated local projection errors. -/
theorem roundingError_closed (ρ T C : ℝ) (n : ℕ) :
    roundingError ρ T C n = ((n : ℝ) * T + (n : ℝ) * ((n : ℝ) - 1) * C / 2) * ρ := by
  induction n with
  | zero => simp [roundingError]
  | succ n ih => rw [roundingError, ih]; push_cast; ring

private theorem posterior_entry_error (M : StaticModel S D A O) (grid : BeliefGrid S G)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hterm : ∀ d s, |M.declarationCost d s| ≤ T)
    (hstep : ∀ a s, |M.measurementCost a s| ≤ C) (n : ℕ) (b : Belief S)
    (hgrid : ∀ i, |table M grid n i - value M n (grid.point i).weight| ≤
      roundingError grid.radius T C n) :
    |onlineValue M grid n b - value M n b.weight| ≤
      roundingError grid.radius T C n + (T + (n : ℝ) * C) * grid.radius := by
  let i := grid.round b
  change |table M grid n i - value M n b.weight| ≤ _
  have hl := value_sub_abs_le M hC hterm hstep n (grid.point i).weight b.weight
  calc
    _ ≤ |table M grid n i - value M n (grid.point i).weight| +
        |value M n (grid.point i).weight - value M n b.weight| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (hgrid i)
      (hl.trans (mul_le_mul_of_nonneg_left (grid.cover b)
        (add_nonneg hT (mul_nonneg (Nat.cast_nonneg n) hC))))

/-- Near-zero observation probabilities create no denominator loss in the
grid approximation. The local projection error is weighted by a probability. -/
theorem table_error (M : StaticModel S D A O) (grid : BeliefGrid S G)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hterm : ∀ d s, |M.declarationCost d s| ≤ T)
    (hstep : ∀ a s, |M.measurementCost a s| ≤ C) (n : ℕ) (i : G) :
    |table M grid n i - value M n (grid.point i).weight| ≤ roundingError grid.radius T C n := by
  induction n generalizing i with
  | zero => simp [table, value, roundingError]
  | succ n ih =>
    rw [table, value_succ_bayes]
    apply minCost_sub_abs_le
    intro a
    let b := grid.point i
    let e := roundingError grid.radius T C (n + 1)
    cases a with
    | none =>
      change |stopCost M b.weight - stopCost M b.weight| ≤ e
      rw [sub_self, abs_zero]
      exact roundingError_nonneg grid.radius_nonneg hT hC _
    | some a =>
      change |(linearCost (M.measurementCost a) b.weight +
        ∑ o, obsProb M a o b * onlineValue M grid n (posterior M a o b)) -
          (linearCost (M.measurementCost a) b.weight +
            ∑ o, obsProb M a o b * value M n (posterior M a o b).weight)| ≤ e
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ o, |obsProb M a o b * onlineValue M grid n (posterior M a o b) -
            obsProb M a o b * value M n (posterior M a o b).weight| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ o, obsProb M a o b * e := by
          apply Finset.sum_le_sum
          intro o _
          have hp := obsProb_nonneg M a o b
          rw [← mul_sub, abs_mul, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left
            (posterior_entry_error M grid hT hC hterm hstep n (posterior M a o b) ih) hp
        _ = e := by rw [← Finset.sum_mul, sum_obsProb, one_mul]

/-- The online error includes the offline table error and one additional
projection of the query belief. -/
theorem online_value_error (M : StaticModel S D A O) (grid : BeliefGrid S G)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hterm : ∀ d s, |M.declarationCost d s| ≤ T)
    (hstep : ∀ a s, |M.measurementCost a s| ≤ C) (n : ℕ) (b : Belief S) :
    |onlineValue M grid n b - value M n b.weight| ≤
      ((n : ℝ) + 1) * (T + (n : ℝ) * C / 2) * grid.radius := by
  have h := posterior_entry_error M grid hT hC hterm hstep n b
    (table_error M grid hT hC hterm hstep n)
  rw [roundingError_closed] at h
  convert h using 1
  ring

/-- Prices for primitive operations of the table implementation. A branch
update price includes its probability and posterior, and the score price
includes its accumulator and minimum comparison. -/
structure TablePrices where
  declaration : ℕ
  measurementScore : ℕ
  branchUpdate : ℕ
  projection : ℕ
  lookup : ℕ

variable [Fintype G]

/-- Sum the offline work for all terminal rows and backward layers. -/
def offlineCharge (p : TablePrices) (n : ℕ) (_grid : BeliefGrid S G)
    (_model : StaticModel S D A O) : ℕ :=
  (∑ _ : G, ∑ _ : D, p.declaration) +
    (∑ _ : Fin n, ∑ _ : G, ((∑ _ : D, p.declaration) +
      (∑ _ : A, (p.measurementScore + ∑ _ : O, (p.branchUpdate + p.projection + p.lookup)))))

omit [Nonempty D] in
/-- Table construction is charged per grid point, action, observation
and backward layer. -/
theorem offlineCharge_eq (p : TablePrices) (n : ℕ) (grid : BeliefGrid S G)
    (M : StaticModel S D A O) :
    offlineCharge p n grid M = Fintype.card G * (Fintype.card D * p.declaration +
      n * (Fintype.card D * p.declaration + Fintype.card A * (p.measurementScore +
        Fintype.card O * (p.branchUpdate + p.projection + p.lookup)))) := by
  simp [offlineCharge]
  ring

/-- An online value query pays a projection and a lookup. No backward
layer is recomputed for the query. -/
def onlineValueCharge (p : TablePrices) : ℕ := p.projection + p.lookup

end Qatlib.Concepts.CopyDecision.BeliefPlanner
