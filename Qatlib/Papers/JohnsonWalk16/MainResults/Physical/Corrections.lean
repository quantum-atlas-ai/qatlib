/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Compression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact error orders of the two projected entries on page 13

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- Leading common energy including its inverse-size shift. -/
def center (n : ℝ) := -1 - 1/(2*n)

/-- The leading coupling magnitude. -/
def splitting (n : ℝ) := Real.sqrt 6 / (n*Real.sqrt n)

/-- Explicit size of the correction to the u diagonal. -/
theorem diagonal_bound (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    |diagonalTerm n v| ≤ 87/n^2 := by
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  have hg : 0 < gammaC n := by unfold gammaC; positivity
  obtain ⟨h₁,h₂,_⟩ := unit_bounds hm.2.2
  have he := (mode_error hn hm.1 hm.2.1 hm.2.2).2.2
  have s₂ : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have s₃ : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hC : |3*Real.sqrt 3*v 0 - 26*Real.sqrt 2*v 1| ≤ 58 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul (26*Real.sqrt 2),abs_of_pos (by positivity :
      0 < 3*Real.sqrt 3),abs_of_pos (by positivity : 0 < 26*Real.sqrt 2)]
    nlinarith only [s₂,s₃,mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg 3),
      mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg 2)]
  rw [diagonalTerm,abs_mul,abs_div,abs_mul,abs_of_pos hg,abs_of_pos hs]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul (rate_interval hn).2 he (abs_nonneg _) (by positivity)) hs.le)
    hC (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-- The exact two off-diagonal corrections separate normalization and rate effects. -/
theorem transition_eq (hn : 216 ≤ n) (v : Fin 3 → ℝ) :
    transition n v + splitting n =
      splitting n * ((1 - v 0) - 7/(2*n)*v 0) := by
  have hp : 0 < n := by linarith
  rw [transition,small,splitting,gammaC]
  field_simp
  ring

/-- The off-diagonal error really is of order the negative five-halves power. -/
theorem transition_bound (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    |transition n v + splitting n| ≤ 45/(n^2 * Real.sqrt n) := by
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  have he := (mode_error hn hm.1 hm.2.1 hm.2.2).1
  have ha := (unit_bounds hm.2.2).1
  have hh : |(1 - v 0) - 7/(2*n)*v 0| ≤ 15/n := by
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm,abs_mul,abs_of_pos (by positivity : 0 < 7/(2*n))]
    refine (add_le_add he (mul_le_of_le_one_right (by positivity : 0 ≤ 7/(2*n)) ha)).trans ?_
    field_simp
    norm_num
  have hl : Real.sqrt 6 ≤ 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have hc : |splitting n| ≤ 3/(n*Real.sqrt n) := by
    rw [splitting,abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right hl (by positivity)
  rw [transition_eq hn,abs_mul]
  refine (mul_le_mul hc hh (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  norm_num

/-- Uniform version of all four estimates in the compressed matrix. -/
theorem entries_bound (hn : 216 ≤ n) {v : Fin 3 → ℝ} (hm : mode n lam v) :
    |compressed n v 0 0 - center n| ≤ 11/n^2 ∧
    |compressed n v 1 1 - center n| ≤ 141/n^2 ∧
    |compressed n v 0 1 + splitting n| ≤ 45/(n^2*Real.sqrt n) ∧
    compressed n v 0 1 = compressed n v 1 0 := by
  have hp : 0 < n := by linarith
  rw [compression hm]
  refine ⟨?_,?_,transition_bound hn hm,rfl⟩
  · change |Er (gammaC n) n - center n| ≤ _
    rw [Er_at_critical hp.ne',center,add_sub_cancel_left,abs_of_pos (by positivity)]
    field_simp
    norm_num
  change |lam + diagonalTerm n v - center n| ≤ _
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add (show |lam-center n| ≤ 54/n^2 from hm.1)
    (diagonal_bound hn hm)).trans_eq ?_)
  ring

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
