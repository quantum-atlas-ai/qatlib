/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Clauses
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Repetitions
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Parameters
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Read the archived amplitudes from the scheduled circuit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical

variable {n : ℕ}

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable (A : E3Instance n)

open Qatlib.Papers.QAOADepthCut22.MainResults
open Matrix

/-- The explicit uniform amplitude agrees with the tensor product input. -/
theorem plus_eq (x : Basis n) : plus (Fin n) x = plusAmp n := by
  have h : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
    conv => rhs; rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 ^ n by positivity)]
    rw [pow_right_comm, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [plus,plusAmp,Fintype.card_fin,h,Complex.ofReal_inv,Complex.ofReal_pow,inv_pow]

/-- The explicit finite amplitude (4) is the compiled matrix element
of the step with the centered objective. -/
theorem centered (β γ : ℝ) (x : Basis n) :
    state (p := 1) (fun _ => β) (fun _ => γ) A.objectiveValue x =
      qaoaAmp A γ β x := by
  rw [state,circuit,circuit,Matrix.one_mul,Matrix.mulVec,dotProduct,qaoaAmp]
  apply Finset.sum_congr rfl
  intro y _
  rw [step_entry,plus_eq]
  simp [Definitions.q,mixAmp,phaseAmp,neg_mul]

/-- Dropping the half-count scalar introduces a common phase. -/
theorem amplitude (β γ : ℝ) (x : Basis n) :
    state (p := 1) (fun _ => β) (fun _ => γ) (clauses A).cost x =
      Complex.exp (-(Complex.I * (γ:ℂ)) * ((A.numEquations:ℂ)/2)) * qaoaAmp A γ β x := by
  rw [← centered]
  simp only [state,circuit,Matrix.one_mul,Matrix.mulVec,dotProduct,step_entry]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [shift]
  push_cast
  rw [mul_add,Complex.exp_add]
  simp only [neg_mul]
  ac_rfl

/-- The probability used in the sign and Taylor arguments is the output
probability of the compiled clause program. -/
theorem weight (β γ : ℝ) (x : Basis n) :
    probability (p := 1) (fun _ => β) (fun _ => γ) (clauses A).cost x =
      measWeight A γ β x := by
  rw [probability,amplitude,norm_mul,measWeight,Complex.normSq_eq_norm_sq]
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]

/-- Expected number of satisfied equations from an actual execution. -/
theorem mean (β γ : ℝ) :
    (clauses A).mean (p := 1) (fun _ => β) (fun _ => γ) =
      (A.numEquations:ℝ)/2 + qaoaExp A γ β := by
  simp only [Clauses.mean,weight,cost]
  exact expected_satisfied_eq A γ β (qaoaNormalized _ _ _)

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
