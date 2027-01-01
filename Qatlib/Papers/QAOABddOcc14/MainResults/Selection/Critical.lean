/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Frequency
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A degree-limited critical polynomial for exact angle selection
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

open Polynomial Polynomial.Chebyshev

/-- One marked term of the derivative as a polynomial in cos γ. -/
def part (A : E3Instance n) (p : Triple n) : ℝ[X] :=
  C ((Fintype.card (Row A p) : ℝ)⁻¹) *
    ∑ x : Row A p, C (signed x * (freq x : ℝ)) * T ℝ (freq x)

/-- Full derivative polynomial, assembled from local tables. -/
def critical (A : E3Instance n) : ℝ[X] :=
  C (1/2) * ∑ p ∈ presentTriples A, part A p

/-- A degree cap independent of input length at fixed occurrence. -/
theorem degree (hb : A.BoundedOccurrence D) : (critical A).natDegree ≤ 3*D+1 := by
  unfold critical
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun p hp => ?_)
  unfold part
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun x _ => ?_)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_T ℝ _).le.trans (frequency_bound hp hb _))

/-- Evaluate a local part using the cosine identity at signed integer
frequencies. -/
theorem part_eval (A : E3Instance n) (p : Triple n) (γ : ℝ) :
    (part A p).eval (Real.cos γ) =
      𝔼 x : Row A p, signed x * (freq x : ℝ) * Real.cos (↑(freq x) * γ) := by
  simp only [part,eval_mul,eval_C,eval_finsetSum,T_real_cos,
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

/-- The full polynomial has value m/2 at 1 by parity orthogonality. -/
theorem initial (A : E3Instance n) :
    (critical A).eval 1 = (A.numEquations:ℝ)/2 := by
  have he (p) (hp : p ∈ presentTriples A) : (part A p).eval 1 = 1 := by
    simpa only [Real.cos_zero,mul_zero,mul_one,moment hp] using part_eval A p 0
  rw [critical,eval_mul,eval_C,eval_finsetSum,Finset.sum_congr rfl he,Finset.sum_const,
    nsmul_eq_mul,mul_one,show (presentTriples A).card = A.numEquations from rfl]
  ring

/-- The optimizer only needs a finite real root list for a nonempty
instance, even if the input uses many more bits than clauses. -/
theorem nonzero (hm : 0 < A.numEquations) : critical A ≠ 0 := by
  intro h
  have h₁ := initial A
  rw [h,eval_zero] at h₁
  exact (ne_of_gt (by positivity : (0:ℝ) < A.numEquations/2)) h₁.symm

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
