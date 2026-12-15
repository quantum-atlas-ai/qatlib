/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Qatlib.Foundations.Dynamics.Evolution.TimeEvolution.DysonError.FactorialTail

@[expose] public section

/-!
# Homogeneous Taylor steps for linear differential equations

For a scaled generator `Z = hA`, the homogeneous update in [Krovi2022], Section 5,
uses the degree-`k` polynomial for `exp Z`. The estimates hold in a real Banach
algebra with unit of norm one. In particular, bounded operators on a nonzero
finite-dimensional complex Euclidean space carry the spectral norm, and the
homogeneous relative error is measured in the Euclidean vector norm.

The vector error bound treats the homogeneous case of Theorem 3. It uses a single
factorial cutoff for every step up to the specified horizon. The affine update
and the condition number of the padded linear system are outside this development.

[Source preprint, version 5](https://arxiv.org/abs/2202.01054v5).
-/

namespace Qatlib.Papers.LinNonlinDE22.MainResults

open NormedSpace (exp)
open Qatlib.Foundations.TimeEvolution.DysonError (factorial_tail_le)

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The Taylor polynomial of the operator exponential through degree `k`, inclusive. -/
noncomputable def taylorStep (Z : B) (k : ℕ) : B :=
  ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) • Z ^ j

/-- A tail after the first `n` Taylor coefficients is bounded by the scalar exponential tail. -/
private theorem exp_tail_norm_le [NormOneClass B] (Z : B) (n : ℕ) :
    ‖exp Z - ∑ j ∈ Finset.range n, ((j.factorial : ℝ)⁻¹) • Z ^ j‖ ≤
      ‖Z‖ ^ n / (n.factorial : ℝ) * Real.exp ‖Z‖ := by
  let a (j : ℕ) : B := ((j.factorial : ℝ)⁻¹) • Z ^ j
  have hs : Summable a := NormedSpace.expSeries_summable' (𝕂 := ℝ) Z
  have hn : Summable (fun j => ‖a (j + n)‖) :=
    (summable_nat_add_iff n).2 (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) Z)
  have he : exp Z - ∑ j ∈ Finset.range n, a j = ∑' j, a (j + n) := by
    rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z).tsum_eq,
      ← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
  rw [he]
  calc
    _ ≤ ∑' j, ‖a (j + n)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j, ‖Z‖ ^ (j + n) / ((j + n).factorial : ℝ) := by
      apply hn.tsum_le_tsum _ ((summable_nat_add_iff n).2
        (Real.summable_pow_div_factorial ‖Z‖))
      intro j
      change ‖((j + n).factorial : ℝ)⁻¹ • Z ^ (j + n)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)
    _ ≤ _ := factorial_tail_le _ (norm_nonneg Z) _

/-- For `‖Z‖ ≤ 1`, the degree-`k` Taylor remainder is at most `e/(k+1)!`
as in [Krovi2022], Lemma 12. -/
theorem norm_exp_sub_taylor_step_le [NormOneClass B] (Z : B) (k : ℕ) (hZ : ‖Z‖ ≤ 1) :
    ‖exp Z - taylorStep Z k‖ ≤ Real.exp 1 / ((k + 1).factorial : ℝ) := by
  refine (exp_tail_norm_le Z (k + 1)).trans ?_
  rw [div_mul_eq_mul_div₀, div_le_div_iff_of_pos_right (by positivity)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _) hZ) |>.trans
    (Real.exp_le_exp.mpr hZ)

/-- The right-normalized one-step error is at most `e²/(k+1)!` for `‖Z‖ ≤ 1`
as in [Krovi2022], Lemma 7. The exact inverse is `exp (-Z)`. -/
theorem norm_relative_taylor_step_error_le [NormOneClass B] (Z : B) (k : ℕ) (hZ : ‖Z‖ ≤ 1) :
    ‖(exp Z - taylorStep Z k) * exp (-Z)‖ ≤ Real.exp 1 ^ 2 / ((k + 1).factorial : ℝ) := by
  have hneg : ‖exp (-Z)‖ ≤ Real.exp 1 := by
    refine (show ‖exp (-Z)‖ ≤ Real.exp ‖-Z‖ by simpa using exp_tail_norm_le (-Z) 0).trans ?_
    simpa using Real.exp_le_exp.mpr hZ
  calc
    _ ≤ ‖exp Z - taylorStep Z k‖ * ‖exp (-Z)‖ := norm_mul_le _ _
    _ ≤ (Real.exp 1 / ((k + 1).factorial : ℝ)) * Real.exp 1 :=
      mul_le_mul (norm_exp_sub_taylor_step_le Z k hZ) hneg (norm_nonneg _) (by positivity)
    _ = _ := by ring

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
/-- The geometric accumulation of a perturbation of the unit is bounded by
`(1 + ε)^j - 1` if its one-step error is at most `ε`. -/
private theorem norm_one_sub_pow_le [NormOneClass B] (Q : B) {ε : ℝ}
    (hQ : ‖1 - Q‖ ≤ ε) (j : ℕ) :
    ‖1 - Q ^ j‖ ≤ (1 + ε) ^ j - 1 := by
  have hnorm : ‖Q‖ ≤ 1 + ε := by
    calc
      ‖Q‖ = ‖(1 : B) - (1 - Q)‖ := by rw [sub_sub_cancel]
      _ ≤ 1 + ε := by
        simpa only [norm_one] using ((norm_sub_le (1 : B) (1 - Q)).trans (add_le_add le_rfl hQ))
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, show (1 : B) - Q ^ j * Q = (1 - Q ^ j) * Q + (1 - Q) by
        rw [sub_mul, one_mul]; abel]
      calc
        _ ≤ ‖1 - Q ^ j‖ * ‖Q‖ + ‖1 - Q‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
        _ ≤ ((1 + ε) ^ j - 1) * (1 + ε) + ε :=
          add_le_add (mul_le_mul ih hnorm (norm_nonneg _) ((norm_nonneg _).trans ih)) hQ
        _ = _ := by rw [pow_succ]; ring

omit [CompleteSpace B] in
/-- The Taylor polynomial commutes with any element that commutes with its generator. -/
private theorem commute_taylor_step (Z W : B) (h : Commute Z W) (k : ℕ) :
    Commute (taylorStep Z k) W := by
  exact Commute.sum_left _ _ W fun j _ => (h.pow_left j).smul_left _

/-- Exact forward and backward exponential steps cancel after the same number of steps. -/
private theorem exp_neg_pow_mul_exp_pow (Z : B) (j : ℕ) :
    exp (-Z) ^ j * exp Z ^ j = 1 := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  rw [← NormedSpace.exp_nsmul, ← NormedSpace.exp_nsmul,
    ← NormedSpace.exp_add_of_commute (((Commute.refl Z).neg_left.smul_left j).smul_right j),
    ← smul_add, neg_add_cancel, smul_zero, NormedSpace.exp_zero]

/-- A single cutoff gives the right-normalized error estimate for every step through `m`,
as in [Krovi2022], Lemma 9 and Remark 5. -/
theorem norm_relative_taylor_powers_error_le [NormOneClass B] (Z : B) (k m : ℕ)
    (hZ : ‖Z‖ ≤ 1) (hm : (m : ℝ) * (Real.exp 1 ^ 2 / ((k + 1).factorial : ℝ)) ≤ 1) :
    ∀ j : ℕ, j ≤ m → ‖(exp Z ^ j - taylorStep Z k ^ j) * exp (-Z) ^ j‖ ≤
      (Real.exp 1 - 1) * (j * (Real.exp 1 ^ 2 / ((k + 1).factorial : ℝ))) := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  let ε : ℝ := Real.exp 1 ^ 2 / ((k + 1).factorial : ℝ)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  intro j hj
  have hjε : (j : ℝ) * ε ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hε).trans hm
  have hc := (commute_taylor_step Z (-Z) (Commute.refl Z).neg_right k).exp_right
  have hinv : exp Z ^ j * exp (-Z) ^ j = 1 := by
    simpa using exp_neg_pow_mul_exp_pow (-Z) j
  have hlocal : ‖1 - taylorStep Z k * exp (-Z)‖ ≤ ε := by
    have hforward : exp Z * exp (-Z) = 1 := by
      simpa using exp_neg_pow_mul_exp_pow (-Z) 1
    simpa only [sub_mul, hforward] using norm_relative_taylor_step_error_le Z k hZ
  have hpow := norm_one_sub_pow_le (taylorStep Z k * exp (-Z)) hlocal j
  rw [hc.mul_pow] at hpow
  rw [sub_mul, hinv]
  refine hpow.trans ?_
  have hlinear : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have hexp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ε) hlinear j
  rw [← Real.exp_nat_mul] at hexp
  have hchord := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - (j : ℝ) * ε by linarith) (show 0 ≤ (j : ℝ) * ε by positivity)
    (show 1 - (j : ℝ) * ε + (j : ℝ) * ε = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hchord
  linarith

/-- A factorial cutoff for homogeneous propagation also bounds the normalized operator
error uniformly by `δ` through the final step. -/
private theorem norm_relative_taylor_powers_error_le_of_cutoff [NormOneClass B] (Z : B)
    (k m : ℕ) {δ : ℝ} (hZ : ‖Z‖ ≤ 1) (hδ : δ ≤ 1)
    (hcut : (m : ℝ) * Real.exp 1 ^ 3 ≤ δ * ((k + 1).factorial : ℝ)) :
    ∀ j : ℕ, j ≤ m → ‖(exp Z ^ j - taylorStep Z k ^ j) * exp (-Z) ^ j‖ ≤ δ := by
  let ε : ℝ := Real.exp 1 ^ 2 / ((k + 1).factorial : ℝ)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hscaled : Real.exp 1 * ((m : ℝ) * ε) ≤ δ := by
    dsimp [ε]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ = (m : ℝ) * Real.exp 1 ^ 3 := by ring
      _ ≤ _ := hcut
  have hm : (m : ℝ) * ε ≤ 1 := by
    calc
      _ ≤ Real.exp 1 * ((m : ℝ) * ε) := le_mul_of_one_le_left (by positivity) he
      _ ≤ 1 := hscaled.trans hδ
  intro j hj
  refine (norm_relative_taylor_powers_error_le Z k m hZ hm j hj).trans ?_
  calc
    _ ≤ Real.exp 1 * ((j : ℝ) * ε) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
    _ ≤ Real.exp 1 * ((m : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hε)
        (Real.exp_pos _).le
    _ ≤ δ := hscaled

/-- If the exact powers through step `m` have spectral norm at most `C`, then the Taylor
powers have norm at most `C(1+δ)` under the homogeneous factorial cutoff of [Krovi2022],
Lemma 13. The same `C` and `δ` apply to every step. -/
theorem norm_taylor_powers_le [NormOneClass B] (Z : B) (k m : ℕ) {C δ : ℝ}
    (hZ : ‖Z‖ ≤ 1) (hδ : δ ≤ 1)
    (hcut : (m : ℝ) * Real.exp 1 ^ 3 ≤ δ * ((k + 1).factorial : ℝ))
    (hC : ∀ j : ℕ, j ≤ m → ‖exp Z ^ j‖ ≤ C) :
    ∀ j : ℕ, j ≤ m → ‖taylorStep Z k ^ j‖ ≤ C * (1 + δ) := by
  intro j hj
  let R := (exp Z ^ j - taylorStep Z k ^ j) * exp (-Z) ^ j
  have hR : ‖R‖ ≤ δ := norm_relative_taylor_powers_error_le_of_cutoff Z k m hZ hδ hcut j hj
  have hfactor : (1 - R) * exp Z ^ j = taylorStep Z k ^ j := by
    simp [R, sub_mul, mul_assoc, exp_neg_pow_mul_exp_pow]
  have hsub : ‖1 - R‖ ≤ 1 + δ := by
    simpa only [norm_one] using ((norm_sub_le (1 : B) R).trans (add_le_add le_rfl hR))
  calc
    _ = ‖(1 - R) * exp Z ^ j‖ := by rw [hfactor]
    _ ≤ ‖1 - R‖ * ‖exp Z ^ j‖ := norm_mul_le _ _
    _ ≤ (1 + δ) * C := mul_le_mul hsub (hC j hj) (norm_nonneg _)
      (add_nonneg zero_le_one ((norm_nonneg R).trans hR))
    _ = _ := mul_comm _ _

/-- The homogeneous case of [Krovi2022], Theorem 3. With one factorial cutoff for the
whole trajectory, the truncated step is within `δ` times the exact state's norm at every
time `j h` through `m h`. For a complex Euclidean state space these are Euclidean norms. -/
theorem norm_homogeneous_solution_error_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    (Z : E →L[ℂ] E) (x₀ : E) (k m : ℕ) {δ : ℝ} (hZ : ‖Z‖ ≤ 1) (hδ : δ ≤ 1)
    (hcut : (m : ℝ) * Real.exp 1 ^ 3 ≤ δ * ((k + 1).factorial : ℝ)) :
    ∀ j : ℕ, j ≤ m → ‖exp (j • Z) x₀ - (taylorStep Z k ^ j) x₀‖ ≤ δ * ‖exp (j • Z) x₀‖ := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  intro j hj
  rw [NormedSpace.exp_nsmul]
  let R := (exp Z ^ j - taylorStep Z k ^ j) * exp (-Z) ^ j
  have hR : ‖R‖ ≤ δ := norm_relative_taylor_powers_error_le_of_cutoff Z k m hZ hδ hcut j hj
  have hfactor : R * exp Z ^ j = exp Z ^ j - taylorStep Z k ^ j := by
    simp only [R, mul_assoc, exp_neg_pow_mul_exp_pow, mul_one]
  rw [← sub_apply, ← hfactor]
  change ‖R ((exp Z ^ j) x₀)‖ ≤ _
  exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

end Qatlib.Papers.LinNonlinDE22.MainResults
