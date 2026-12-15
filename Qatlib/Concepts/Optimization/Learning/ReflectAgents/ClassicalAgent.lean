/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Capped flag search in finite classical kernels

A transition is indexed by destination first, and each column is a
probability distribution. At every rejected check the next check starts
from the actual rejected state. The finite recursions give accepted-output
mass, survival mass, and expected check count. The column-constant case
has exact one-step mixing and geometric survival. General mixing rates
and the reflecting agent's full cost contract are separate results.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Concepts.ReflectAgents

/-- A finite transition kernel, indexed by destination and then source. -/
structure ClassicalColumnKernel (S : Type*) [Fintype S] where
  /-- Transition probability for the given destination and source. -/
  weight : S → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  nonneg : ∀ y x, 0 ≤ weight y x
  /-- The outgoing probabilities from each source sum to one. -/
  column_sum : ∀ x, ∑ y, weight y x = 1

variable {S : Type*} [Fintype S]

/-- Apply a column kernel to a state distribution. -/
def classicalKernelStep (P : ClassicalColumnKernel S) (distribution : S → ℝ) : S → ℝ :=
  fun y => ∑ x, distribution x * P.weight y x

/-- A kernel with one and the same probability vector in every column. -/
def constantColumnKernel (p : S → ℝ) (hpos : ∀ y, 0 ≤ p y) (htotal : ∑ y, p y = 1) :
    ClassicalColumnKernel S where
  weight y _ := p y
  nonneg y _ := hpos y
  column_sum _ := htotal

/-- The column-constant kernel reaches its common column after one step from any normalized law. -/
theorem classicalKernelStep_constantColumn (p : S → ℝ) (hpos : ∀ y, 0 ≤ p y)
    (htotal : ∑ y, p y = 1) (distribution : S → ℝ) (hdistribution : ∑ x, distribution x = 1) :
    classicalKernelStep (constantColumnKernel p hpos htotal) distribution = p := by
  funext y
  change (∑ x, distribution x * p y) = p y
  rw [← Finset.sum_mul, hdistribution, one_mul]

/-- The part of a transition accepted by its destination flag. -/
def acceptedTransition (P : ClassicalColumnKernel S) (flag : S → Bool) (y x : S) : ℝ :=
  if flag y then P.weight y x else 0

/-- The part of a transition rejected by its destination flag. -/
def rejectedTransition (P : ClassicalColumnKernel S) (flag : S → Bool) (y x : S) : ℝ :=
  if flag y then 0 else P.weight y x

/-- The probability of a specified first accepted output within the check budget. -/
def acceptedBy (P : ClassicalColumnKernel S) (flag : S → Bool) (target : S) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, x => acceptedTransition P flag target x +
    ∑ y, rejectedTransition P flag y x * acceptedBy P flag target n y

/-- The probability of reaching the end of the budget without any accepted output. -/
def rejectionSurvival (P : ClassicalColumnKernel S) (flag : S → Bool) : ℕ → S → ℝ
  | 0, _ => 1
  | n + 1, x => ∑ y, rejectedTransition P flag y x * rejectionSurvival P flag n y

/-- The finite accepted-output law is nonnegative. -/
theorem acceptedBy_nonneg (P : ClassicalColumnKernel S) (flag : S → Bool)
    (target : S) (n : ℕ) (source : S) : 0 ≤ acceptedBy P flag target n source := by
  induction n generalizing source with
  | zero => exact le_rfl
  | succ n ih =>
    apply add_nonneg
    · unfold acceptedTransition
      split <;> simp [P.nonneg]
    · apply Finset.sum_nonneg
      intro y _
      apply mul_nonneg _ (ih y)
      unfold rejectedTransition
      split <;> simp [P.nonneg]

/-- The accepted-output masses together with survival account for all probability. -/
theorem sum_acceptedBy_add_survival (P : ClassicalColumnKernel S) (flag : S → Bool)
    (n : ℕ) (source : S) :
    (∑ target, acceptedBy P flag target n source) + rejectionSurvival P flag n source = 1 := by
  induction n generalizing source with
  | zero => simp [acceptedBy, rejectionSurvival]
  | succ n ih =>
    simp only [acceptedBy, rejectionSurvival, Finset.sum_add_distrib]
    have hcomm : (∑ target, ∑ y, rejectedTransition P flag y source * acceptedBy P flag target n y) =
        ∑ y, rejectedTransition P flag y source * ∑ target, acceptedBy P flag target n y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum ..).symm)
    rw [hcomm, add_assoc, ← Finset.sum_add_distrib]
    simp only [← mul_add, ih, mul_one]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ y, P.weight y source := by
        apply Finset.sum_congr rfl
        intro y _
        cases h : flag y <;> simp [acceptedTransition, rejectedTransition, h]
      _ = 1 := P.column_sum source

/-- The expectation of the number of checks performed before the cap. -/
def expectedCappedChecks (P : ClassicalColumnKernel S) (flag : S → Bool)
    (n : ℕ) (source : S) : ℝ :=
  ∑ j ∈ Finset.range n, rejectionSurvival P flag j source

/-- A column-constant kernel has exact geometric rejection survival. -/
theorem rejectionSurvival_constantColumn (p : S → ℝ) (hpos : ∀ y, 0 ≤ p y)
    (htotal : ∑ y, p y = 1) (flag : S → Bool) (n : ℕ) (source : S) :
    rejectionSurvival (constantColumnKernel p hpos htotal) flag n source =
      (∑ y, if flag y then 0 else p y) ^ n := by
  induction n generalizing source with
  | zero => simp [rejectionSurvival]
  | succ n ih =>
    rw [rejectionSurvival]
    simp only [ih]
    change (∑ y, (if flag y then 0 else p y) * (∑ z, if flag z then 0 else p z) ^ n) = _
    rw [← Finset.sum_mul, pow_succ']

/-- The expected capped check count in the constant-column model is a finite geometric sum. -/
theorem expectedCappedChecks_constantColumn (p : S → ℝ) (hpos : ∀ y, 0 ≤ p y)
    (htotal : ∑ y, p y = 1) (flag : S → Bool) (n : ℕ) (source : S) :
    expectedCappedChecks (constantColumnKernel p hpos htotal) flag n source =
      ∑ j ∈ Finset.range n, (∑ y, if flag y then 0 else p y) ^ j := by
  simp only [expectedCappedChecks, rejectionSurvival_constantColumn]

end Qatlib.Concepts.ReflectAgents
