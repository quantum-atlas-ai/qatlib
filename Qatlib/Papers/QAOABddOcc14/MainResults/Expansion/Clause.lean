/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Expansion.Error
public import Qatlib.Papers.QAOABddOcc14.MainResults.Expansion.Linear
public import Qatlib.Papers.QAOABddOcc14.MainResults.Expansion.Scale
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The measured clause sine polynomial and its uniform remainder
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Expansion

open scoped BigOperators Nat

variable {n k D : ℕ}

open Readout
variable {p : Triple n} {A : E3Instance n}

/-- Coefficient of the signal before multiplication by one half. -/
def coeff (A : E3Instance n) (p : Triple n) (j : ℕ) :=
  sineCoeff j * 𝔼 x : Basis n, term A p x * changeAt A p x ^ j

/-- The constant and every positive even coefficient vanish. -/
theorem coeff_even (A : E3Instance n) (p : Triple n) {j : ℕ} (h : Even j) :
    coeff A p j = 0 := by rw [coeff,even_coeff h,zero_mul]

/-- Each present clause contributes one half after the physical
normalization, independently of its sign. -/
theorem coeff_one (hp : p ∈ presentTriples A) : coeff A p 1 = 1 := by
  simp only [coeff,first_coeff,pow_one,first_moment hp,one_mul]

/-- Finite polynomial approximating a marked response. -/
def truncated (A : E3Instance n) (p : Triple n) (k : ℕ) (γ : ℝ) :=
  ∑ j ∈ Finset.range (k+1), coeff A p j * γ^j

/-- The Taylor truncation commutes with the physical input average. -/
theorem truncated_eq (A : E3Instance n) (p : Triple n) (k : ℕ) (γ : ℝ) :
    truncated A p k γ =
      𝔼 x : Basis n, term A p x * approx k (γ * changeAt A p x) := by
  simp only [truncated,approx,Finset.mul_sum,Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff,Finset.mul_expect,Finset.expect_mul]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [mul_pow];ring

/-- Global remainder bound, before the marked score is halved. -/
theorem clause_error (hp : p ∈ presentTriples A) (hb : A.BoundedOccurrence D)
    (hD : 0 < D) (hk : Odd k) (γ : ℝ) :
    |signal A γ p - truncated A p k γ| ≤
      (9 * Real.sqrt D * |γ|)^(k+2) := by
  rw [signal,truncated_eq,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine le_trans ?_ (bound hp hb hD (show Odd (k+2) by
    obtain ⟨m,rfl⟩ := hk;exact ⟨m+1,by omega⟩) γ)
  apply Finset.expect_le_expect
  intro x _
  have hu : |term A p x| = 1 := by
    rcases term_cases hp x with h|h <;> simp [h]
  rw [← mul_sub,abs_mul,hu,one_mul]
  exact sine_error hk _

end Qatlib.Papers.QAOABddOcc14.MainResults.Expansion
