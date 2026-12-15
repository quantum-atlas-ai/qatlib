/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Precision.FloatBounds.UnitExp.QuarterTurnTaylor

/-!
# Contractive quadratic powers for phase evaluation

The polynomial `1 - y² + i y` is in the unit disk for `|y| ≤ 1`.
Evaluating it at an angle divided by a positive integer and taking that
integer power approximates the unit phase. On a Poisson grid the angle is
formed using the stored dyadic π literal. The entire evaluation uses rational
coordinates and exact multiplication, with no fixed-width truncation.
-/

@[expose] public section

namespace Qatlib.Foundations.FloatBounds.UnitExp

/-- Exact rational evaluation of a complex power by successive multiplication. -/
def rationalPower (z : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 =>
    let p := rationalPower z n
    (p.1 * z.1 - p.2 * z.2, p.1 * z.2 + p.2 * z.1)

/-- Casting the rational evaluation gives the complex power. -/
theorem to_complex_rational_power (z : ℚ × ℚ) (n : ℕ) :
    toComplex (rationalPower z n) = toComplex z ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [rationalPower, toComplex]
  | succ n ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;> simp [rationalPower, toComplex, Complex.mul_re, Complex.mul_im]

/-- The rational quadratic `1 - y² + i y`. -/
def phaseQuadratic (y : ℚ) : ℚ × ℚ := (1 - y ^ 2, y)

/-- The quadratic lies in the closed unit disk for angles of magnitude at most one. -/
theorem norm_phase_quadratic_le_one (y : ℚ) (hy : |(y : ℝ)| ≤ 1) :
    ‖toComplex (phaseQuadratic y)‖ ≤ 1 := by
  have hsq : ‖toComplex (phaseQuadratic y)‖ ^ 2 = 1 - (y : ℝ) ^ 2 + (y : ℝ) ^ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toComplex, phaseQuadratic]
    ring
  have h4 : (y : ℝ) ^ 4 ≤ (y : ℝ) ^ 2 := by
    simpa only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using
      (pow_le_pow_of_le_one (abs_nonneg _) hy (by decide : 2 ≤ 4))
  nlinarith [norm_nonneg (toComplex (phaseQuadratic y))]

/-- The local quadratic error includes the difference from the Taylor coefficient `-1/2`. -/
theorem phase_quadratic_error (y : ℚ) (hy : |(y : ℝ)| ≤ 1) :
    ‖phase (y : ℝ) - toComplex (phaseQuadratic y)‖ ≤ 5 / 6 * |(y : ℝ)| ^ 2 := by
  have hs : toComplex (taylorPair y 3) - toComplex (phaseQuadratic y) =
      ((y : ℝ) ^ 2 / 2 : ℝ) := by
    apply Complex.ext <;>
      simp [taylorPair, phaseQuadratic, toComplex, Finset.sum_range_succ,
        imaginaryPower, Nat.factorial, -Complex.ofReal_pow]
    ring
  have hh := Complex.exp_bound' (x := Complex.I * ((y : ℝ) : ℂ)) (n := 3) (by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hh
  norm_num [Nat.factorial] at hh
  have ht : ‖phase (y : ℝ) - toComplex (taylorPair y 3)‖ ≤ |(y : ℝ)| ^ 3 / 3 := by
    rw [phase, Complex.ofReal_ratCast, to_complex_taylor_pair]
    linarith
  have h3 : |(y : ℝ)| ^ 3 ≤ |(y : ℝ)| ^ 2 :=
    pow_le_pow_of_le_one (abs_nonneg _) hy (by decide : 2 ≤ 3)
  have h := norm_sub_le_norm_sub_add_norm_sub (phase (y : ℝ))
    (toComplex (taylorPair y 3)) (toComplex (phaseQuadratic y))
  rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  rw [← sq_abs (y : ℝ)] at h
  linarith

/-- Taking an integer power on the closed unit disk amplifies errors by at most the exponent. -/
private theorem norm_pow_sub_pow_le (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ n * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - w ^ (n + 1) =
        z ^ n * (z - w) + (z ^ n - w ^ n) * w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Nat.cast_succ]
    have hzn := pow_le_one₀ (norm_nonneg z) hz (n := n)
    calc
      _ ≤ 1 * ‖z - w‖ + (n * ‖z - w‖) * 1 := by gcongr
      _ = _ := by ring

/-- Divide the angle by the power count, evaluate the quadratic, and take that power. -/
def approxRadians (x : ℚ) (r : ℕ) : ℚ × ℚ :=
  rationalPower (phaseQuadratic (x / r)) r

/-- On the full interval `[-2, 2]`, every power count `r ≥ 2` has error at most `4/r`. -/
theorem approx_radians_error (r : ℕ) (hr : 2 ≤ r) (x : ℚ) (hx : |(x : ℝ)| ≤ 2) :
    ‖phase (x : ℝ) - toComplex (approxRadians x r)‖ ≤ 4 / (r : ℝ) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hy : |((x / (r : ℚ) : ℚ) : ℝ)| ≤ 1 := by
    rw [Rat.cast_div, Rat.cast_natCast, abs_div, abs_of_pos hr0, div_le_iff₀ hr0, one_mul]
    exact hx.trans hr2
  have he : phase (x : ℝ) = phase ((x / (r : ℚ) : ℚ) : ℝ) ^ r := by
    rw [phase, phase, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    field_simp [hrc]
  rw [he, approxRadians, to_complex_rational_power]
  refine (norm_pow_sub_pow_le _ _ (norm_phase _).le (norm_phase_quadratic_le_one _ hy) r).trans ?_
  refine (mul_le_mul_of_nonneg_left (phase_quadratic_error _ hy) hr0.le).trans ?_
  rw [Rat.cast_div, Rat.cast_natCast, abs_div, abs_of_pos hr0, div_pow]
  have hs : |(x : ℝ)| ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr
  calc
    _ ≤ (r : ℝ) * (5 / 6 * ((2 : ℝ) ^ 2 / (r : ℝ) ^ 2)) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith

/-- Form the Poisson grid angle using the dyadic π literal and evaluate the quadratic power. -/
def approxPoissonGrid (j M r : ℕ) : ℚ × ℚ :=
  approxRadians (dyadicPi * j / (2 * M)) r

/-- Uniform modulus error on Poisson grid angles, including the error of the π literal. -/
theorem approx_poisson_grid_error (r : ℕ) (hr : 2 ≤ r) {j M : ℕ} (hM : 0 < M)
    (hj : j ≤ M) :
    ‖phase (Real.pi * j / (2 * M)) - toComplex (approxPoissonGrid j M r)‖ ≤
      4 / (r : ℝ) + 1 / 10 ^ 16 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hj' : (j : ℝ) ≤ M := by exact_mod_cast hj
  have hd : 0 ≤ (dyadicPi : ℝ) ∧ (dyadicPi : ℝ) ≤ 4 := by norm_num [dyadicPi]
  let x : ℚ := dyadicPi * j / (2 * M)
  have hx : (x : ℝ) = (dyadicPi : ℝ) * (j / (2 * M)) := by
    push_cast [x]
    ring
  have hf : 0 ≤ (j : ℝ) / (2 * M) ∧ (j : ℝ) / (2 * M) ≤ 1 / 2 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hb : |(x : ℝ)| ≤ 2 := by
    rw [hx, abs_of_nonneg (mul_nonneg hd.1 hf.1)]
    calc
      _ ≤ (4 : ℝ) * (1 / 2) := mul_le_mul hd.2 hf.2 hf.1 (by norm_num)
      _ = _ := by norm_num
  have ha : |Real.pi * j / (2 * M) - (x : ℝ)| ≤ 1 / 10 ^ 16 := by
    rw [hx, show Real.pi * j / (2 * M) - (dyadicPi : ℝ) * (j / (2 * M)) =
      (Real.pi - (dyadicPi : ℝ)) * (j / (2 * M)) by ring,
      abs_mul, abs_of_pos dyadic_pi_deficit.1, abs_of_nonneg hf.1]
    calc
      _ ≤ (2 / 10 ^ 16 : ℝ) * (1 / 2) :=
        mul_le_mul dyadic_pi_deficit.2.le hf.2 hf.1 (by norm_num)
      _ = _ := by norm_num
  exact (norm_sub_le_norm_sub_add_norm_sub _ (phase (x : ℝ)) _).trans <|
    (add_le_add ((norm_phase_sub_phase_le _ _).trans ha)
      (approx_radians_error r hr x hb)).trans_eq (add_comm _ _)

end Qatlib.Foundations.FloatBounds.UnitExp
