/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.LocalDeviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cosine damping in terms of the actual coordinate variances

The linear variance correction is within γ⁴ of the desired
exponential factor, uniformly on coefficients bounded by one half.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Fixed

open Readout Estimate Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

private theorem scalar (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2 := by
  rw [Real.exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity : 0 < x+1) (Real.add_one_le_exp _)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_nonneg hx 3]

variable {V P : Type} [Fintype P] {m : ℕ} {A : Drive V P m} {γ M : ℝ}

/-- Second moment and variance agree at each centered coordinate. -/
theorem variance (hc : A.centered) (i : Fin m) :
    (A.law i).variance (A.amplitude i) = A.second i := by
  simp only [FinDist.variance,hc i,sub_zero,Drive.second]

/-- The uniform amplitude bound also bounds the second moment. -/
theorem quarter (ha : A.bounded) (i : Fin m) : A.second i ≤ 1/4 := by
  refine (Avg.mono (A.law i) (f := fun p => A.amplitude i p ^ 2)
    (g := fun _ => 1/4) ?_).trans_eq (Avg.constant _ _)
  intro p
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (ha i p) 2).trans_eq (by norm_num)

/-- The cosine factor admits the exact first variance correction. -/
theorem first (A : Drive V P m) (γ : ℝ) (i : Fin m) :
    1 - 2*γ^2*A.second i ≤ A.cosine i γ := by
  have h (p : P) : 1 - 2*γ^2*(A.amplitude i p ^ 2) ≤ Real.cos (2*γ*A.amplitude i p) := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := 2*γ*A.amplitude i p)]
  have he := Avg.mono (A.law i) h
  rw [Avg.sub,Avg.constant,Avg.mul] at he
  exact he

/-- Variance proxy for a single cosine. M may be any common upper
bound on the second moments of the other selected terms. -/
theorem exponential (ha : A.bounded) (i : Fin m) (hM : A.second i ≤ M) (γ : ℝ) :
    Real.exp (-2*γ^2*M) ≤ A.cosine i γ + γ^4 := by
  have hx : 0 ≤ 2*γ^2*A.second i :=
    mul_nonneg (by positivity) (second_nonneg A i)
  have hu : 2*γ^2*A.second i ≤ γ^2 := by
    linarith only [mul_le_mul_of_nonneg_left (quarter ha i) (sq_nonneg γ),sq_nonneg γ]
  have h : -2*γ^2*M ≤ -(2*γ^2*A.second i) := by
    linarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg γ)]
  exact (Real.exp_le_exp.mpr h).trans ((scalar _ hx).trans
    (add_le_add (first A γ i) ((pow_le_pow_left₀ hx hu 2).trans_eq (by ring))))

end Qatlib.Papers.QAOACSP16.MainResults.Fixed
