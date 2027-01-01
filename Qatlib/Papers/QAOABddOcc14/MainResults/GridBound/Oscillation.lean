/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Roots
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Remove a double zero while preserving the node alternation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Polynomial Polynomial.Chebyshev

variable {k : ℕ} {P : ℝ[X]}

/-- A double zero at the origin factors off x² on evaluation. -/
theorem remove_zero (h₀ : P.coeff 0 = 0) (h₁ : P.coeff 1 = 0) (x : ℝ) :
    P.eval x = x^2 * P.divX.divX.eval x := by
  have h : X * P.divX = P := by simpa [h₀] using X_mul_divX_add P
  have h' : X * P.divX.divX = P.divX := by
    simpa [coeff_divX,h₁] using X_mul_divX_add P.divX
  calc
    _ = (X * P.divX).eval x := by rw [h]
    _ = x * (X * P.divX.divX).eval x := by rw [h',eval_mul,eval_X]
    _ = _ := by rw [eval_mul,eval_X,pow_two,mul_assoc]

/-- Consecutive opposite phases enforce strict opposite signs. -/
theorem alternating (h : ∀ i ≤ k, 0 < (-1:ℝ)^i * P.eval (node k i))
    (i : ℕ) (hi : i < k) :
    P.eval (node k (i+1)) * P.eval (node k i) < 0 := by
  have hp := mul_pos (h (i+1) hi) (h i hi.le)
  rw [mul_mul_mul_comm, pow_succ, mul_right_comm ((-1:ℝ)^i),
    ← pow_add,← two_mul, (even_two_mul i).neg_one_pow] at hp
  simpa using hp

/-- A polynomial of degree at most k with zero constant and linear
terms cannot strictly alternate on the full set of k+1 nodes. -/
theorem no_alternation (hk : 0 < k) (hP : P.natDegree ≤ k)
    (h₀ : P.coeff 0 = 0) (h₁ : P.coeff 1 = 0)
    (h : ∀ i ≤ k, 0 < (-1:ℝ)^i * P.eval (node k i)) : False := by
  have hq (i : ℕ) (hi : i ≤ k) : 0 < (-1:ℝ)^i * P.divX.divX.eval (node k i) := by
    have he := h i hi
    rw [remove_zero h₀ h₁,mul_left_comm] at he
    exact pos_of_mul_pos_right he (sq_nonneg _)
  have he := crossings hk (alternating hq)
  rw [natDegree_divX_eq_natDegree_tsub_one,natDegree_divX_eq_natDegree_tsub_one] at he
  omega

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
