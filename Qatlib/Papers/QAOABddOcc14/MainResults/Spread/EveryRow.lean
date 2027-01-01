/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Mass
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact success probability for the winner over all printed rows
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {r : ℕ}

/-- Whether an entire row of measured data missed the target. -/
def failure (A : E3Instance n) (D : ℕ) (ω : Fin r → Basis n) : ℝ :=
  if ∀ j, (clauses A).cost (ω j) < target D A.numEquations then 1 else 0

/-- The best measured assignment reaches the target precisely when at
least one row succeeds. -/
theorem dichotomy (A : E3Instance n) (hr : 0 < r) (ω : Table n D r) :
    (if target D A.numEquations ≤ (A.satisfiedCount (output A ω) : ℝ) then (1:ℝ) else 0) +
      (∏ i, failure A D (ω i)) = 1 := by
  obtain ⟨⟨i,j,h⟩,hbest⟩ := selected A hr ω
  split
  · next he =>
    have hz : failure A D (ω i) = 0 := by
      refine ite_eq_right (fun hh => ?_)
      have hj := hh j
      rw [cost,h] at hj
      exact (not_lt_of_ge he) hj
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,add_zero]
  · next he =>
    rw [zero_add]
    refine Finset.prod_eq_one fun a _ => ite_eq_left fun b => ?_
    rw [cost]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (hbest a b)) (lt_of_not_ge he)

/-- The probability of all r misses in one row. -/
theorem row_failure (A : E3Instance n) (D r : ℕ) (i : Fin (order D + 1)) :
    (Sampling.record (clauses A) r (point i)).expect (failure A D) =
      (missed A D (angle D (order D) i) (Real.pi/4)) ^ r := by
  have h := FiniteLikelihood.all_samples_mass
    (Sampling.law (clauses A) (point i).1 (point i).2) r
    (fun x => (clauses A).cost x < target D A.numEquations)
  unfold missed
  simp only [Sampling.law,point,weight,probEvent,Finset.sum_filter] at h
  simpa [Sampling.record,Sampling.law,point,expect,failure,probOf,Physical.weight,Finset.sum_filter] using h

/-- Exact product for the probability of failing on the whole table. -/
theorem all_rows (A : E3Instance n) (D : ℕ) (hr : 0 < r) :
    chance A D D r + (∏ i : Fin (order D + 1),
      (missed A D (angle D (order D) i) (Real.pi/4)) ^ r) = 1 := by
  have h := independentSampleLaw_expect_prod
    (fun i : Fin (order D + 1) => Sampling.record (clauses A) r (point i))
    (fun _ => failure A D)
  change (records A D r).expect (fun ω => ∏ i, failure A D (ω i)) =
    ∏ i, (Sampling.record (clauses A) r (point i)).expect (failure A D) at h
  simp_rw [row_failure] at h
  rw [← h,chance]
  unfold expect
  rw [← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) (records A D r).sum_one
  rw [← mul_add,dichotomy A hr,mul_one]

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
