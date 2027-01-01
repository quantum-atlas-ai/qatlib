/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sine Taylor coefficients in (26)–(28), with the factorial kept explicit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Expansion

open scoped BigOperators Nat

variable {n k D : ℕ}

/-- Coefficient of the j-th power in the Taylor expansion about zero. -/
def sineCoeff (j : ℕ) := ((j ! : ℝ)⁻¹) * iteratedDeriv j Real.sin 0

/-- The even coefficients vanish, including the constant term. -/
theorem even_coeff {j : ℕ} (h : Even j) : sineCoeff j = 0 := by
  obtain ⟨m,rfl⟩ := h
  rw [sineCoeff,← two_mul,Real.iteratedDeriv_even_sin]
  simp

/-- The signs and denominators of the nonzero terms in (27). -/
theorem odd_coeff (j : ℕ) :
    sineCoeff (2*j+1) = (-1:ℝ)^j / ((2*j+1) ! : ℝ) := by
  rw [sineCoeff,Real.iteratedDeriv_odd_sin]
  simp [div_eq_mul_inv,mul_comm]

/-- The linear coefficient is one. -/
theorem first_coeff : sineCoeff 1 = 1 := by simpa using odd_coeff 0

/-- The truncated odd sine series through order k. -/
def approx (k : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (k+1), sineCoeff j * x^j

/-- All truncations have zero constant term. -/
theorem approx_zero (k : ℕ) : approx k 0 = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = 0
  · subst j;rw [even_coeff Even.zero,zero_mul]
  · rw [zero_pow h,mul_zero]

/-- At odd k the truncation also gives the Taylor polynomial through
degree k+1. -/
theorem skip_even (hk : Odd k) (x : ℝ) : approx (k+1) x = approx k x := by
  rw [approx,Finset.sum_range_succ,even_coeff hk.add_one,zero_mul,add_zero]
  rfl

/-- Identification with the calculus library's local Taylor polynomial. -/
theorem approx_eq {x : ℝ} (hx : 0 ≠ x) (k : ℕ) :
    taylorWithinEval Real.sin k (Set.uIcc 0 x) 0 x = approx k x := by
  rw [taylor_within_apply,approx]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
    Real.contDiff_sin.contDiffAt Set.left_mem_uIcc,sub_zero,smul_eq_mul,sineCoeff]
  ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Expansion
