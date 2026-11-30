/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.EllipticIsog10.MainResults.SpectralMixing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-state spectral mixing

The walk stays put with probability three quarters and changes state with
probability one quarter. The tests use a target distinct from the start and
exercise the Euclidean norm bound, the logarithmic time guarantee, the
deletion estimate and the smooth-set probability bound.
-/

set_option warningAsError true

open Matrix Real
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Papers.EllipticIsog10.MainResults

/-- The two-state walk that mixes a fair resampling step with a holding step. -/
private noncomputable def lazyWalk : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 + uniformProjection (Fin 2))

/-- Each row of the two-state walk has total mass one. -/
private theorem lazyWalk_row (i : Fin 2) : ∑ j, lazyWalk i j = 1 := by
  fin_cases i <;> norm_num [lazyWalk, uniformProjection, Fin.sum_univ_two, Matrix.one_apply]

/-- Each column of the two-state walk has total mass one. -/
private theorem lazyWalk_col (j : Fin 2) : ∑ i, lazyWalk i j = 1 := by
  fin_cases j <;> norm_num [lazyWalk, uniformProjection, Fin.sum_univ_two, Matrix.one_apply]

/-- The centered two-state walk is half the difference of the two permutations,
scaled by its holding weight. -/
private theorem lazyWalk_norm : ‖lazyWalk - uniformProjection (Fin 2)‖ ≤ 1 / 2 := by
  let swap : Matrix (Fin 2) (Fin 2) ℝ := (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ
  have hsplit : lazyWalk - uniformProjection (Fin 2) = (1 / 4 : ℝ) • (1 - swap) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [lazyWalk, uniformProjection, swap, Equiv.Perm.permMatrix,
        PEquiv.toMatrix, Equiv.swap_apply_def, Matrix.one_apply]
  have hswap : ‖swap‖ ≤ 1 := Matrix.permMatrix_l2_opNorm_le _
  have hid : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by simp
  rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  have h := norm_sub_le (1 : Matrix (Fin 2) (Fin 2) ℝ) swap
  linarith

/-- Two steps make the squared centered norm at most half the uniform mass. -/
private theorem lazyWalk_two_steps :
    ‖lazyWalk - uniformProjection (Fin 2)‖ ^ 2 ≤ (Fintype.card (Fin 2) : ℝ)⁻¹ / 2 := by
  calc
    _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) lazyWalk_norm _
    _ = _ := by norm_num

example : lazyWalk 0 1 = (1 : ℝ) / 4 := by
  norm_num [lazyWalk, uniformProjection, Matrix.one_apply]

example : |lazyWalk 0 1| ≤ ‖lazyWalk‖ :=
  abs_entry_le_operator_norm lazyWalk 0 1

example : (1 : ℝ) / (2 * 2) ≤ (lazyWalk ^ 2) 0 1 := by
  simpa using subset_mass_ge_half_uniform lazyWalk lazyWalk_row lazyWalk_col
    (t := 2) (by decide) lazyWalk_two_steps 0 {1}

example : ∃ t : ℕ, 0 < t ∧ (1 : ℝ) / (2 * 2) ≤ (lazyWalk ^ t) 0 1 := by
  obtain ⟨C, hC, hmix⟩ := uniform_logarithmic_mixing 1 (by norm_num)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let t := ⌈C * log 2 / log 2⌉₊
  refine ⟨t, ?_, ?_⟩
  · have ht : C * log 2 / log 2 ≤ t := Nat.le_ceil _
    have : 0 < (t : ℝ) :=
      (div_pos (mul_pos (by linarith) hlog) hlog).trans_le ht
    exact_mod_cast this
  · have hD : 1 < log (exp 2) := by rw [log_exp]; norm_num
    have hrate : ‖lazyWalk - uniformProjection (Fin 2)‖ ≤
        exp (-(1 : ℝ) * log (log (exp 2))) := by
      rw [log_exp, neg_mul, one_mul, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
      simpa only [one_div] using lazyWalk_norm
    have ht : C * log (Fintype.card (Fin 2)) / log (log (exp 2)) ≤ (t : ℝ) := by
      rw [log_exp]
      simpa using (Nat.le_ceil (C * log 2 / log 2))
    simpa using hmix (by decide : 2 ≤ Fintype.card (Fin 2)) lazyWalk
      lazyWalk_row lazyWalk_col hD hrate ht 0 {1}

example : ‖lazyWalk - uniformProjection (Fin 2)‖ ≤ ((1 / 4 : ℝ) + (1 / 2) * 0) / (1 - 1 / 2) := by
  let J := uniformProjection (Fin 2)
  let P := (1 - (1 / 2 : ℝ)) • lazyWalk + (1 / 2 : ℝ) • J
  have hsplit : P - J = (1 / 2 : ℝ) • (lazyWalk - J) := by
    ext i j
    simp [P]
    ring
  have hP : ‖P - J‖ ≤ 1 / 4 := by
    rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith [lazyWalk_norm]
  exact retained_operator_norm_le P lazyWalk J (by norm_num) (by norm_num) rfl hP
    (by change ‖J - J‖ ≤ 0; simp)

example : (sqrt (exp 2))⁻¹ / (2 * log (exp 2)) ≤ (lazyWalk ^ 2) 0 1 := by
  have hD : 1 < exp 2 := one_lt_exp_iff.mpr (by norm_num)
  have hclass : (Fintype.card (Fin 2) : ℝ) ≤ sqrt (exp 2) * log (exp 2) := by
    rw [log_exp]
    norm_num
  have hsmooth : sqrt (exp 2) * (sqrt (exp 2))⁻¹ ≤ (({1} : Finset (Fin 2)).card : ℝ) := by
    rw [mul_inv_cancel₀ (by positivity)]
    simp
  simpa using smooth_trial_mass_lower lazyWalk lazyWalk_row lazyWalk_col
    (t := 2) (by decide) lazyWalk_two_steps 0 {1} hD (by positivity) hclass hsmooth

#print axioms abs_entry_le_operator_norm
#print axioms subset_mass_ge_half_uniform
#print axioms uniform_logarithmic_mixing
#print axioms retained_operator_norm_le
#print axioms smooth_trial_mass_lower
