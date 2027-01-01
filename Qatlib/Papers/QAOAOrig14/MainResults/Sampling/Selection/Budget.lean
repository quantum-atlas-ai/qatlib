/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Concentration

@[expose] public section

/-!
# An executable sweep budget using only integer arithmetic

The resolution covers a third of the target tolerance. Two more thirds
pay for choosing a row by a noisy mean. Increasing the repetitions
linearly in the number of rows makes a single union bound sufficient.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

open Optimization

/-- Subdivisions for m clauses, n bits, p layers and target error 1/k. -/
def subdivisions (m n p k : ℕ) := 1 + 24*m*p*(n+2*m)*k

/-- Executions per row at failure probability at most 1/s for the entire table. -/
def repetitions (m p N k s : ℕ) := 1 + 9*k^2*m^2*s*(N+1)^(2*p)

/-- Total number of measured circuit executions, including all rows. -/
def executions (m n p k s : ℕ) :=
  let N := subdivisions m n p k
  (N+1)^(2*p) * repetitions m p N k s

/-- The grid resolution is positive, including for a constant objective. -/
theorem subdivisions_pos (m n p k : ℕ) : 0 < subdivisions m n p k := by
  unfold subdivisions
  positivity

/-- At least one sample is taken in each row. -/
theorem repetitions_pos (m p N k s : ℕ) : 0 < repetitions m p N k s := by
  unfold repetitions
  positivity

/-- The integer resolution meets the analytic mesh estimate. -/
theorem mesh (m n p k : ℕ) :
    scale m n p / (1/(3*k : ℝ)) ≤ subdivisions m n p k := by
  have h : n*Real.pi + m*(2*Real.pi) ≤ ((n : ℝ)+2*m)*4 := by
    linarith only [mul_le_mul_of_nonneg_left Real.pi_le_four (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left Real.pi_le_four (Nat.cast_nonneg (α := ℝ) m)]
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)*m*p*(3*k) by positivity)
  rw [scale,div_div_eq_mul_div,div_one,subdivisions]
  push_cast
  linarith only [hb]

/-- The repetition budget controls all row errors simultaneously. -/
theorem budget (m p N s : ℕ) {k : ℕ} (hk : 0 < k) :
    (s : ℝ) * ((N+1 : ℕ) : ℝ)^(2*p) * (m : ℝ)^2 ≤
      repetitions m p N k s * (1/(3*k : ℝ))^2 := by
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),repetitions]
  push_cast
  linarith

/-- The budget is the cardinality of the actual row and sample indices. -/
theorem counted (m n p k s : ℕ) :
    let N := subdivisions m n p k
    let r := repetitions m p N k s
    Fintype.card (Row p N × Fin r) = executions m n p k s := by
  intro N r
  exact sweep_size

/-- For fixed p, k and s the right side is a polynomial in n and m.
The bound keeps the dependence on depth in the exponent. -/
theorem polynomial (m n p k s : ℕ) :
    executions m n p k s ≤
      (2 + 24*m*p*(n+2*m)*k)^(4*p) * (1 + 9*k^2*m^2*s) := by
  let N := subdivisions m n p k
  let g := (N+1)^(2*p)
  have h : 1 ≤ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hs : (2 + 24*m*p*(n+2*m)*k)^(4*p) = g*g := by
    rw [show 2 + 24*m*p*(n+2*m)*k = N+1 by unfold N subdivisions; omega,
      show 4*p = 2*p+2*p by omega,pow_add]
  rw [hs]
  change g * (1 + 9*k^2*m^2*s*g) ≤ g*g*(1 + 9*k^2*m^2*s)
  calc
    _ ≤ g * (g + 9*k^2*m^2*s*g) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
    _ = _ := by ring

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
