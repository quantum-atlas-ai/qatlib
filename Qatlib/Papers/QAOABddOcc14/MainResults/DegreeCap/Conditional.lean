/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap.Limits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Typical instances versus a typical joint experiment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap

variable {n : ℕ}

open Real (sqrt sin cos exp log)
open Joint (angle)

variable {d : ℕ}

open Joint Latin Incidence
open Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable (T : Finset (Triple n)) (γ b : ℝ)

/-- Probability of hitting a threshold when the signs are already fixed. -/
def chance (ε : T → Bool) : ℝ :=
  (Physical.draw (Physical.clauses (ofAssign T ε)) (Real.pi/4) (-γ)).expect
    (fun x => if b ≤ score T (ε,x) then 1 else 0)

/-- This conditional probability is computed on the original measured law. -/
theorem bounds (ε : T → Bool) : 0 ≤ chance T γ b ε ∧ chance T γ b ε ≤ 1 := by
  let p := Physical.draw (Physical.clauses (ofAssign T ε)) (Real.pi/4) (-γ)
  constructor
  · refine Finset.sum_nonneg fun z _ => mul_nonneg (p.nonneg z) ?_
    exact ite_nonneg zero_le_one le_rfl
  · refine le_trans ?_ p.sum_one.le
    refine Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (p.nonneg z) ?_
    dsimp only
    split <;> simp

/-- Averaging the conditional probabilities gives the joint event. -/
theorem mixture :
    (∑ ε, assignWeight T * chance T γ b ε) = success T γ b :=
  (condition T γ (fun z => if b ≤ score T z then 1 else 0)).symm

/-- Proportion of sign assignments with conditional success at least η. -/
def frequent (η : ℝ) :=
  ∑ ε, assignWeight T * (if η ≤ chance T γ b ε then (1 : ℝ) else 0)

/-- Proportion with conditional failure at least η. -/
def exceptional (η : ℝ) :=
  ∑ ε, assignWeight T * (if η ≤ 1 - chance T γ b ε then (1 : ℝ) else 0)

/-- Control the mass of instances with high conditional failure. -/
theorem exceptional_le {η : ℝ} (hη : 0 < η) :
    exceptional T γ b η ≤ (1 - success T γ b) / η := by
  refine (finite_markov (fun _ => assignWeight T) (fun ε => 1 - chance T γ b ε)
    (fun _ => by unfold assignWeight; positivity)
    (fun ε => sub_nonneg.mpr (bounds T γ b ε).2) η hη).trans_eq ?_
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,assignWeight_sum,mixture]

/-- High conditional success becomes rare whenever joint success vanishes. -/
theorem frequent_le {η : ℝ} (hη : 0 < η) :
    frequent T γ b η ≤ success T γ b / η := by
  rw [← mixture]
  exact finite_markov _ _ (fun _ => by unfold assignWeight; positivity)
    (fun ε => (bounds T γ b ε).1) η hη

end Qatlib.Papers.QAOABddOcc14.MainResults.DegreeCap
