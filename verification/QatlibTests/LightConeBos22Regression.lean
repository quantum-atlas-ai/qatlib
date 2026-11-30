/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LightConeBos22.MainResults.OccupationTails
import Qatlib.Papers.LightConeBos22.MainResults.CompressionLeakage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Occupation tails and compression on a two-level cutoff

The occupation distribution has a nonzero upper tail. The compressed evolution
uses a rank-one projection and a generator coupling the retained and discarded
basis states, with positive evolution time.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.LightConeBos22.MainResults (dExpVal)
open Qatlib.Papers.LightConeBos22.MainResults

namespace QatlibTests.LightConeBos22Regression

/-- Occupation zero or two in the two basis states. -/
private def occupation (i : Fin 2) : ℝ := if i = 0 then 0 else 2

/-- A normalized distribution giving positive mass to both occupation levels. -/
private noncomputable def weight (i : Fin 2) : ℝ := if i = 0 then 99 / 100 else 1 / 100

/-- The occupation weights are positive. -/
private theorem weight_nonneg (i : Fin 2) : 0 ≤ weight i := by fin_cases i <;> norm_num [weight]

/-- Both occupation values are nonnegative. -/
private theorem occupation_nonneg (i : Fin 2) : 0 ≤ occupation i := by
  fin_cases i <;> norm_num [occupation]

/-- The upper tail weighted by the occupation has value one fiftieth. -/
private theorem tail_value :
    dExpVal weight (fun i => if 2 ≤ occupation i then occupation i ^ 1 else 0) =
      1 / 50 := by
  norm_num [dExpVal, Fin.sum_univ_two, weight, occupation]

/-- Every positive occupation moment satisfies one fixed exponential envelope. -/
private theorem moment_envelope (s : ℕ) (hs : 0 < s) :
    dExpVal weight (fun i => occupation i ^ s) ≤
      Real.exp (-1) * ((0 + 2 * (s : ℝ) ^ (1 : ℝ)) / Real.exp 1) ^ s := by
  have he := Real.exp_one_lt_three.le
  have hepos := Real.exp_pos 1
  have hthird : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hepos he
  simp [dExpVal, Fin.sum_univ_two, weight, occupation, zero_pow hs.ne', Real.rpow_one]
  calc
    _ ≤ (1 / 3 : ℝ) * (2 * (s : ℝ) / 3) ^ s := by
      rcases lt_or_ge s 3 with h | h
      · interval_cases s <;> norm_num
      · have h' : (3 : ℝ) ≤ s := by exact_mod_cast h
        exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
          (by positivity) (by norm_num)
    _ ≤ Real.exp (-1) * (2 * (s : ℝ) / Real.exp 1) ^ s :=
      mul_le_mul hthird
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hepos he) _)
        (by positivity) (by positivity)

example : (1 : ℝ) / 50 ≤ dExpVal weight (fun i => occupation i ^ 2) / 2 ^ (2 - 1 : ℕ) := by
  rw [← tail_value]
  exact occupation_tail_le_moment weight occupation weight_nonneg occupation_nonneg 2
    (by norm_num) 1 2 (by decide)

example : (1 : ℝ) / 50 ≤ 2 * Real.exp (-2) := by
  rw [← tail_value]
  have h := occupation_tail_le_exp_of_moment weight occupation weight_nonneg occupation_nonneg
    0 2 1 2 (by norm_num) (by norm_num) (by norm_num) 1 1 (by decide)
    (by norm_num) (moment_envelope 1 (by decide))
  norm_num at h ⊢
  exact h

example : (1 : ℝ) / 50 ≤ 2 * Real.exp (-1) := by
  rw [← tail_value]
  simpa using occupation_tail_le_stretched_exp weight occupation weight_nonneg occupation_nonneg
    0 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
    moment_envelope (by norm_num) (by norm_num)

local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "matrixOperator" => (Matrix.toEuclideanCLM : M ≃⋆ₐ[ℂ] (E →L[ℂ] E))

/-- The orthogonal projection keeping the first occupation basis state. -/
private noncomputable def cutoff : E →L[ℂ] E :=
  matrixOperator (Matrix.diagonal ![1, 0])

/-- A skew-adjoint generator mixing the two occupation basis states. -/
private noncomputable def hopping : E →L[ℂ] E :=
  matrixOperator !![0, -1; 1, 0]

/-- The input is the second occupation basis state, which the cutoff discards. -/
private noncomputable def input : E := WithLp.toLp 2 ![0, 1]

/-- The chosen orthogonal cutoff is idempotent. -/
private theorem cutoff_idem : cutoff * cutoff = cutoff := by
  rw [cutoff, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The chosen cutoff is self-adjoint. -/
private theorem cutoff_star : star cutoff = cutoff := by
  rw [cutoff, ← map_star]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The hopping generator is skew-adjoint. -/
private theorem hopping_star : star hopping = -hopping := by
  rw [hopping, ← map_star, ← map_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

local notation "P" => cutoff
local notation "A" => hopping
local notation "B" => (cutoff * hopping * cutoff)
local notation "C" => (cutoff * hopping * (1 - cutoff))
local notation "ψ" => input

example :
    ‖exp ((1 : ℝ) • A) ψ - exp ((1 : ℝ) • B) ψ‖ ≤
      ‖(1 - P) (exp ((1 : ℝ) • A) ψ)‖ + ‖(1 - P) ψ‖ +
        ∫ s in 0..1, ‖C (exp (((1 : ℝ) - s) • A) ψ)‖ :=
  compression_propagator_error P A cutoff_idem cutoff_star hopping_star 1 (by norm_num) ψ

example :
    let y := P (exp ((1 : ℝ) • (-A)) ψ)
    ‖exp ((1 : ℝ) • A) y - exp ((1 : ℝ) • B) (P (exp ((1 : ℝ) • (-B)) ψ))‖ ≤
      (‖(1 - P) (exp ((1 : ℝ) • A) y)‖ + ‖(1 - P) y‖ +
        ∫ s in 0..1, ‖C (exp (((1 : ℝ) - s) • A) y)‖) +
      (‖(1 - P) (exp ((1 : ℝ) • (-A)) ψ)‖ + ‖(1 - P) ψ‖ +
        ∫ s in 0..1, ‖(P * (-A) * (1 - P)) (exp (((1 : ℝ) - s) • (-A)) ψ)‖) := by
  apply compression_heisenberg_error P A P cutoff_idem cutoff_star hopping_star
  · rw [cutoff, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp
  · norm_num

#print axioms Qatlib.Papers.LightConeBos22.MainResults.occupation_tail_le_moment
#print axioms Qatlib.Papers.LightConeBos22.MainResults.occupation_tail_le_exp_of_moment
#print axioms Qatlib.Papers.LightConeBos22.MainResults.occupation_tail_le_stretched_exp
#print axioms Qatlib.Papers.LightConeBos22.MainResults.compression_propagator_error
#print axioms Qatlib.Papers.LightConeBos22.MainResults.compression_heisenberg_error

end QatlibTests.LightConeBos22Regression
