/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability and postselection of vector Riccati readout

[Krovi2024], Lemmas 10 and 11 use a Euclidean direct sum of the solution register
and one scalar coordinate. Readout keeps the first register after the affine shift.
We bound the error of the normalized projected vectors and the Born weight of the
accepted time and register sectors. The history is supplied explicitly, with norm
bounds on its loaded states. Constructing it with a quantum linear-system solver and
choosing the physical phase of the normalized quotient are separate issues.

Source: [arXiv:2404.07303v1](https://arxiv.org/abs/2404.07303v1).
-/

namespace Qatlib.Papers.QuadHamilton24

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Normalization costs a factor of at most two in the error relative to the reference norm. -/
private theorem normalize_sub_le (u v : EuclideanSpace ℂ ι) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
  have hu' := norm_ne_zero_iff.mpr hu
  have hv' := norm_ne_zero_iff.mpr hv
  have hscalar : (‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖ = (‖v‖ - ‖u‖) / ‖u‖ := by
    field_simp
  calc
    _ = ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by
      congr 1
      simp [smul_sub, sub_smul]
    _ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u - v‖ / ‖u‖ + |‖v‖ - ‖u‖| / ‖u‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_norm]
      congr 1
      · exact mul_comm _ _
      · calc
          _ = |(‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖| := by rw [abs_mul, abs_norm]
          _ = _ := by rw [hscalar, abs_div, abs_norm]
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_right (abs_norm_sub_norm_le v u) (norm_nonneg u)
      rw [norm_sub_rev] at h
      linarith [show 2 * ‖u - v‖ / ‖u‖ = 2 * (‖u - v‖ / ‖u‖) by ring]

/-- Equations (5.21)–(5.34) of [Krovi2024], Lemma 10, for a shift of norm at most one.
The nonzero scalar coordinate `v` gives the Riccati quotient `v⁻¹ • u`. If the relative input
error times the conditioning factor is below one, the approximate readout can be normalized. -/
public theorem riccati_projected_state_error
    (x xhat w : WithLp 2 (EuclideanSpace ℂ ι × ℂ)) (ε : ℝ) (hε : 0 ≤ ε)
    (hw : ‖w‖ ≤ 1) (hu : (x + w).fst ≠ 0) (hv : (x + w).snd ≠ 0)
    (herr : ‖x - xhat‖ ≤ ε * ‖x‖)
    (hsmall : ε * (1 + ‖(x + w).snd⁻¹ • (x + w).fst‖⁻¹ + ‖(x + w).fst‖⁻¹) < 1) :
    (xhat + w).fst ≠ 0 ∧
      ‖‖(x + w).fst‖⁻¹ • (x + w).fst - ‖(xhat + w).fst‖⁻¹ • (xhat + w).fst‖ ≤
        2 * ε * (1 + ‖(x + w).snd⁻¹ • (x + w).fst‖⁻¹ + ‖(x + w).fst‖⁻¹) := by
  let u := (x + w).fst
  let uhat := (xhat + w).fst
  let v := (x + w).snd
  let y := v⁻¹ • u
  let K := 1 + ‖y‖⁻¹ + ‖u‖⁻¹
  change ε * K < 1 at hsmall
  change uhat ≠ 0 ∧ _ ≤ 2 * ε * K
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hy : ‖u‖ = ‖v‖ * ‖y‖ := by
    dsimp only [y]
    rw [norm_smul, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
  have hy' : 0 < ‖y‖ := by
    dsimp only [y]
    rw [norm_smul, norm_inv]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) hun
  have hys : ‖y‖⁻¹ * ‖u‖ = ‖v‖ := calc
    _ = ‖y‖⁻¹ * (‖y‖ * ‖v‖) := congrArg (‖y‖⁻¹ * ·) (hy.trans (mul_comm _ _))
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hy'.ne', one_mul]
  have hk : K * ‖u‖ = ‖u‖ + ‖v‖ + 1 := by
    dsimp only [K]
    rw [add_mul, add_mul, one_mul, inv_mul_cancel₀ hun.ne', hys]
  have hx : ‖x‖ ≤ K * ‖u‖ := by
    have hxy : ‖x + w‖ ≤ ‖u‖ + ‖v‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ _
      nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
    have h : ‖x‖ ≤ ‖x + w‖ + ‖w‖ := by
      simpa only [add_neg_cancel_right, norm_neg] using norm_add_le (x + w) (-w)
    rw [hk]
    linarith
  have he : ‖u - uhat‖ ≤ ε * K * ‖u‖ := calc
    _ ≤ ‖x - xhat‖ := by
      have h := WithLp.norm_fst_le (EuclideanSpace ℂ ι) ((x + w) - (xhat + w))
      simpa only [u, uhat, WithLp.add_fst, WithLp.sub_fst, add_sub_add_right_eq_sub] using h
    _ ≤ ε * ‖x‖ := herr
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hx hε
  have huhat : uhat ≠ 0 := by
    intro hz
    rw [hz, sub_zero] at he
    linarith [mul_lt_mul_of_pos_right hsmall hun]
  refine ⟨huhat, (normalize_sub_le u uhat hu huhat).trans ?_⟩
  apply (div_le_iff₀ hun).2
  nlinarith only [he]

/-- The joint Born weight for the final time window and the first register of a history with
`m` prefix states and `m` identical shifted terminal states. The denominator sums the squared
Euclidean norms over orthogonal time sectors. -/
@[expose] public noncomputable def riccatiHistorySuccess {m : ℕ}
    (earlier : Fin m → WithLp 2 (EuclideanSpace ℂ ι × ℂ))
    (tail : WithLp 2 (EuclideanSpace ℂ ι × ℂ)) : ℝ :=
  (m : ℝ) * ‖tail.fst‖ ^ 2 / ((∑ j, ‖earlier j‖ ^ 2) + (m : ℝ) * ‖tail‖ ^ 2)

/-- A norm-controlled version of the history estimate of [Krovi2024], Lemma 11.
The prefix and shifted terminal norms are at most `3U` and `4U`, respectively, and the
terminal projection has at most one-half relative error. This yields the stronger reciprocal
bound `1/(100 g)` for `g = U²/‖u‖²`, uniformly in the number of time slots and the dimension. -/
public theorem riccati_history_success_lower_bound {m : ℕ} (hm : 0 < m)
    (earlier : Fin m → WithLp 2 (EuclideanSpace ℂ ι × ℂ))
    (tail : WithLp 2 (EuclideanSpace ℂ ι × ℂ)) (u : EuclideanSpace ℂ ι) (U : ℝ)
    (hu : u ≠ 0) (hU : ‖u‖ ≤ U) (hp : ∀ j, ‖earlier j‖ ≤ 3 * U)
    (ht : ‖tail‖ ≤ 4 * U) (he : ‖u - tail.fst‖ ≤ ‖u‖ / 2) :
    1 / (100 * (U ^ 2 / ‖u‖ ^ 2)) ≤ riccatiHistorySuccess earlier tail := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hU' := hu'.trans_le hU
  have htail : ‖u‖ / 2 ≤ ‖tail.fst‖ := by
    linarith [norm_sub_norm_le u tail.fst]
  have htpos : 0 < ‖tail‖ := (half_pos hu').trans_le (htail.trans (WithLp.norm_fst_le _ tail))
  have hsum : (∑ j, ‖earlier j‖ ^ 2) ≤ (m : ℝ) * (3 * U) ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin m, (3 * U) ^ 2 := Finset.sum_le_sum fun j _ =>
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hp j)
      _ = _ := by simp
  have hden : (∑ j, ‖earlier j‖ ^ 2) + (m : ℝ) * ‖tail‖ ^ 2 ≤ (m : ℝ) * (25 * U ^ 2) := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4 * U)).2 ht
    have hmul := mul_le_mul_of_nonneg_left hsq hm'.le
    calc
      _ ≤ (m : ℝ) * (3 * U) ^ 2 + (m : ℝ) * (4 * U) ^ 2 := add_le_add hsum hmul
      _ = _ := by ring
  have hnum := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (by positivity : 0 ≤ ‖u‖ / 2) (norm_nonneg _)).2 htail) hm'.le
  calc
    _ = ((m : ℝ) * (‖u‖ / 2) ^ 2) / ((m : ℝ) * (25 * U ^ 2)) := by
      field_simp
      ring
    _ ≤ riccatiHistorySuccess earlier tail := by
      unfold riccatiHistorySuccess
      exact div_le_div₀ (by positivity) hnum (by positivity) hden

end Qatlib.Papers.QuadHamilton24
