/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Variance
public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Variance
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Sample the instance and the actual measured string in a single probability space
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Joint

variable {n : ℕ}

open Real (pi)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Incidence

variable (T : Finset (Triple n)) (γ : ℝ)

/-- The output experiment in Section III. First sample the equation
signs uniformly, then measure the actual program for those signs. -/
def law : FinDist ((T → Bool) × Basis n) where
  prob z := assignWeight T * measWeight (ofAssign T z.1) (-γ) (pi/4) z.2
  nonneg z := mul_nonneg (by unfold assignWeight; positivity) (measWeight_nonneg _ _ _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,qaoaNormalized,mul_one]
    exact assignWeight_sum T

/-- Integer number of satisfied equations on the joint sample. -/
def score (z : (T → Bool) × Basis n) : ℝ := (ofAssign T z.1).satisfiedCount z.2

/-- Split the joint expectation into uniform signs and conditional
measurements of the physical gate schedules. -/
theorem condition (f : (T → Bool) × Basis n → ℝ) :
    (law T γ).expect f =
      ∑ ε : T → Bool, assignWeight T * (Physical.draw (Physical.clauses (ofAssign T ε))
        (pi/4) (-γ)).expect (fun x => f (ε,x)) := by
  rw [FinDist.expect,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [FinDist.expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change assignWeight T * measWeight (ofAssign T ε) (-γ) (pi/4) x * f (ε,x) = _
  rw [mul_assoc,← Physical.weight]
  rfl

/-- The conditional mean is the physical score plus the missing constant
of (5), independent of how the signs were chosen. -/
theorem conditional_mean (ε : T → Bool) :
    (Physical.draw (Physical.clauses (ofAssign T ε)) (pi/4) (-γ)).expect
        (fun x => score T (ε,x)) =
      T.card / (2:ℝ) + qaoaExp (ofAssign T ε) (-γ) (pi/4) := by
  unfold score
  simp_rw [← Physical.cost]
  rw [← ofAssign_numEquations T ε,← Physical.mean]
  rfl

/-- The score averaged over both sources of randomness. -/
theorem mean :
    (law T γ).expect (score T) = T.card / (2:ℝ) + meanExp T (-γ) (pi/4) := by
  rw [condition]
  simp_rw [conditional_mean,mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,assignWeight_sum,one_mul]
  rfl

end Qatlib.Papers.QAOABddOcc14.MainResults.Joint
