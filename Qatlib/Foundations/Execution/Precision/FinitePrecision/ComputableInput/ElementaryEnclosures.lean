/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Precision.FinitePrecision.ComputableInput.DyadicNames
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Rational kernels for elementary functions

Integer square root gives an enclosure on the nonnegative half-line. The trigonometric kernel
uses the real and imaginary parts of a complex exponential Taylor polynomial on a bounded
interval. The logarithm kernel expands at one with a specified contraction margin and a
positive lower bound for input perturbations. All kernels accept rationals and emit signed
grid numerators using only integer and rational operations.
-/

open scoped BigOperators

namespace Qatlib.Foundations.FinitePrecision.ComputableInput

/-- Rounds the nonnegative square root down by applying integer square root after scaling. -/
def sqrtDown (p : ℕ) (q : ℚ) : ℤ :=
  Nat.sqrt (⌊q * (grid p : ℚ) ^ 2⌋.toNat)

/-- For a nonnegative rational, the integer square-root procedure encloses the root
in a single grid cell. -/
theorem sqrt_down_bounds (p : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    (decode p (sqrtDown p q) : ℝ) ≤ Real.sqrt q ∧
      Real.sqrt q ≤ (decode p (sqrtDown p q) : ℝ) + radius p := by
  let z : ℚ := q * (grid p : ℚ) ^ 2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hfloor : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
  have hlo := Int.floor_le z
  have hhi := Int.lt_floor_add_one z
  let r := Nat.sqrt ⌊z⌋.toNat
  have hrlo : (r : ℝ) ^ 2 ≤ (⌊z⌋ : ℝ) := by
    have h := Nat.sqrt_le' ⌊z⌋.toNat
    exact_mod_cast (show (r : ℤ) ^ 2 ≤ ⌊z⌋ by
      simpa only [Int.toNat_of_nonneg hfloor, Nat.cast_pow] using
        (Int.ofNat_le.mpr h))
  have hrhi : (⌊z⌋ : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
    have h : ⌊z⌋.toNat + 1 ≤ (r + 1) ^ 2 := Nat.lt_succ_sqrt' _
    exact_mod_cast (show ⌊z⌋ + 1 ≤ ((r : ℤ) + 1) ^ 2 by
      simpa only [Int.toNat_of_nonneg hfloor, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        (Int.ofNat_le.mpr h))
  have hD : (0 : ℝ) < grid p := by exact_mod_cast grid_pos p
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq : (Real.sqrt (q : ℝ) * grid p) ^ 2 = (z : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hqR]
    simp [z]
  have hlow : (r : ℝ) ^ 2 ≤ (z : ℝ) := hrlo.trans (by exact_mod_cast hlo)
  have hhigh : (z : ℝ) ≤ ((r : ℝ) + 1) ^ 2 :=
    (show (z : ℝ) ≤ (⌊z⌋ : ℝ) + 1 by exact_mod_cast hhi.le).trans hrhi
  have hnon : 0 ≤ Real.sqrt (q : ℝ) * grid p := by positivity
  constructor
  · rw [decode_cast, div_le_iff₀ hD]
    change (r : ℝ) ≤ _
    rw [← hsq] at hlow
    exact (sq_le_sq₀ (by positivity) hnon).mp hlow
  · rw [decode_cast, radius, ← add_div, le_div_iff₀ hD]
    change _ ≤ (r : ℝ) + 1
    rw [← hsq] at hhigh
    exact (sq_le_sq₀ hnon (by positivity)).mp hhigh

/-- A positive lower bound on the exact input gives a linear perturbation bound for
square root, even when the approximating rational is zero. -/
theorem sqrt_down_interval (p : ℕ) (q : ℚ) (hq : 0 ≤ q) {x e g : ℝ}
    (hg : 0 < g) (hx : g ^ 2 ≤ x) (he : |(q : ℝ) - x| ≤ e) :
    (decode p (sqrtDown p q) : ℝ) - e / g ≤ Real.sqrt x ∧
      Real.sqrt x ≤ (decode p (sqrtDown p q) : ℝ) + e / g + radius p := by
  have hx0 : 0 ≤ x := (sq_nonneg g).trans hx
  have hgx : g ≤ Real.sqrt x := (Real.le_sqrt hg.le hx0).mpr hx
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hsum : g ≤ Real.sqrt (q : ℝ) + Real.sqrt x := by
    linarith [Real.sqrt_nonneg (q : ℝ)]
  have hprod : |Real.sqrt (q : ℝ) - Real.sqrt x| *
      (Real.sqrt (q : ℝ) + Real.sqrt x) = |(q : ℝ) - x| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (q : ℝ) + Real.sqrt x by positivity), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt hqR, Real.sq_sqrt hx0]
  have h : |Real.sqrt (q : ℝ) - Real.sqrt x| ≤ e / g :=
    (le_div_iff₀ hg).mpr
      ((mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans (hprod ▸ he))
  obtain ⟨hl, hu⟩ := sqrt_down_bounds p q hq
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

/-- The rational real and imaginary coordinates of a power of `i q`. -/
def imaginaryPower (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 =>
    let z := imaginaryPower q n
    (-q * z.2, q * z.1)

/-- The two rational recurrence coordinates represent a complex power. -/
theorem imaginary_power_cast (q : ℚ) (n : ℕ) :
    Complex.mk (imaginaryPower q n).1 (imaginaryPower q n).2 =
      ((q : ℝ) * Complex.I : ℂ) ^ n := by
  induction n with
  | zero => refine Complex.ext ?_ ?_ <;> simp [imaginaryPower]
  | succ n ih =>
    rw [pow_succ, ← ih]
    refine Complex.ext ?_ ?_ <;> simp [imaginaryPower, Complex.mul_re, Complex.mul_im] <;> ring

/-- Real and imaginary Taylor coordinates, in the order cosine then sine. -/
def trigPolynomial (q : ℚ) (n : ℕ) : ℚ × ℚ :=
  (∑ k ∈ Finset.range n, (imaginaryPower q k).1 / k.factorial,
   ∑ k ∈ Finset.range n, (imaginaryPower q k).2 / k.factorial)

/-- The Taylor coordinates give the complex exponential truncation. -/
theorem trig_polynomial_cast (q : ℚ) (n : ℕ) :
    Complex.mk (trigPolynomial q n).1 (trigPolynomial q n).2 =
      ∑ k ∈ Finset.range n, ((q : ℝ) * Complex.I : ℂ) ^ k / k.factorial := by
  simp_rw [← imaginary_power_cast]
  refine Complex.ext ?_ ?_ <;> simp [trigPolynomial, Rat.cast_sum, Complex.re_sum, Complex.im_sum, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re, Complex.div_ofReal_im]

/-- The local Taylor truncation has a uniform geometric error in the complex Euclidean norm. -/
theorem trig_polynomial_error (q : ℚ) (n : ℕ) (hq : |(q : ℝ)| ≤ 1 / 2) :
    ‖Complex.exp ((q : ℝ) * Complex.I) -
        Complex.mk (trigPolynomial q n).1 (trigPolynomial q n).2‖ ≤
      3 * (1 / 2 : ℝ) ^ n := by
  rw [trig_polynomial_cast]
  have hz : ‖((q : ℝ) * Complex.I : ℂ)‖ ≤ 1 / 2 := by
    simpa [norm_mul, Real.norm_eq_abs] using hq
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
  rw [mul_comm (3 : ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
    ((Real.exp_le_exp.mpr (hz.trans (by norm_num))).trans Real.exp_one_lt_three.le)
    (Real.exp_nonneg _) (by positivity)

/-- Rounds both local Taylor coordinates to the same binary grid. -/
def trigDown (p n : ℕ) (q : ℚ) : ℤ × ℤ :=
  (roundDown p (trigPolynomial q n).1, roundDown p (trigPolynomial q n).2)

/-- Each rounded coordinate has a certified interval at the exact angle, incorporating both
Taylor truncation and the error in the rational input. -/
theorem trig_down_interval (p n : ℕ) (q : ℚ) {x e : ℝ}
    (hq : |(q : ℝ)| ≤ 1 / 2) (he : |(q : ℝ) - x| ≤ e) :
    let E := 3 * (1 / 2 : ℝ) ^ n + e
    let c := (decode p (trigDown p n q).1 : ℝ)
    let s := (decode p (trigDown p n q).2 : ℝ)
    (c - E ≤ Real.cos x ∧ Real.cos x ≤ c + E + radius p) ∧
      (s - E ≤ Real.sin x ∧ Real.sin x ≤ s + E + radius p) := by
  have h := trig_polynomial_error q n hq
  have hc := (Complex.abs_re_le_norm _).trans h
  have hs := (Complex.abs_im_le_norm _).trans h
  have hc' : |((trigPolynomial q n).1 : ℝ) - Real.cos q| ≤ 3 * (1 / 2 : ℝ) ^ n := by
    rw [abs_sub_comm]
    simpa only [Complex.sub_re, Complex.exp_ofReal_mul_I_re] using hc
  have hs' : |((trigPolynomial q n).2 : ℝ) - Real.sin q| ≤ 3 * (1 / 2 : ℝ) ^ n := by
    rw [abs_sub_comm]
    simpa only [Complex.sub_im, Complex.exp_ofReal_mul_I_im] using hs
  constructor
  · apply rounded_interval
    rw [show ((trigPolynomial q n).1 : ℝ) - Real.cos x =
      ((trigPolynomial q n).1 - Real.cos q) + (Real.cos q - Real.cos x) by ring]
    exact (abs_add_le _ _).trans
      (add_le_add hc' ((Real.abs_cos_sub_cos_le _ _).trans he))
  · apply rounded_interval
    rw [show ((trigPolynomial q n).2 : ℝ) - Real.sin x =
      ((trigPolynomial q n).2 - Real.sin q) + (Real.sin q - Real.sin x) by ring]
    exact (abs_add_le _ _).trans
      (add_le_add hs' ((Real.abs_sin_sub_sin_le _ _).trans he))

/-- The first `n` terms of the rational logarithm expansion about one, rounded down. -/
def logDown (p n : ℕ) (q : ℚ) : ℤ :=
  roundDown p (-∑ k ∈ Finset.range n, (1 - q) ^ (k + 1) / (k + 1 : ℕ))

/-- On the positive half-line above a common lower bound, the logarithm has a uniform
perturbation constant given by the reciprocal of that lower bound. -/
theorem log_perturbation {a b g : ℝ} (hg : 0 < g) (ha : g ≤ a) (hb : g ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / g := by
  have ha' := hg.trans_le ha
  have hb' := hg.trans_le hb
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div ha'.ne' hb'.ne', show a / b - 1 = (a - b) / b by field_simp] at h₁
  rw [Real.log_div hb'.ne' ha'.ne', show b / a - 1 = (b - a) / a by field_simp] at h₂
  apply abs_le.mpr
  constructor
  · have h := div_le_div₀ (abs_nonneg (a - b)) (neg_le_abs (a - b)) hg ha
    rw [show b - a = -(a - b) by ring] at h₂
    linarith
  · exact h₁.trans (div_le_div₀ (abs_nonneg (a - b)) (le_abs_self (a - b)) hg hb)

/-- On a specified contraction interval around one, the logarithm enclosure includes
both the geometric truncation error and the input error divided by the positive gap. -/
theorem log_down_interval (p n : ℕ) (q : ℚ) {x e g ρ : ℝ}
    (hg : 0 < g) (hx : g ≤ x) (hq : g ≤ (q : ℝ))
    (hρ : |1 - (q : ℝ)| ≤ ρ) (hρ₁ : ρ < 1) (he : |(q : ℝ) - x| ≤ e) :
    let E := ρ ^ (n + 1) / (1 - ρ) + e / g
    let c := (decode p (logDown p n q) : ℝ)
    c - E ≤ Real.log x ∧ Real.log x ≤ c + E + radius p := by
  dsimp only [logDown]
  apply rounded_interval
  have h := Real.abs_log_sub_add_sum_range_le (hρ.trans_lt hρ₁) n
  rw [show 1 - (1 - (q : ℝ)) = q by ring] at h
  have ht : |((-∑ k ∈ Finset.range n, (1 - q) ^ (k + 1) / (k + 1 : ℕ) : ℚ) : ℝ)
      - Real.log q| ≤ ρ ^ (n + 1) / (1 - ρ) := by
    simp only [Rat.cast_neg, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_sub, Rat.cast_one, Nat.cast_add_one, Rat.cast_add]
    have hn : (-∑ k ∈ Finset.range n, (1 - (q : ℝ)) ^ (k + 1) / ((k : ℝ) + 1)) - Real.log (q : ℝ)
        = -(∑ k ∈ Finset.range n, (1 - (q : ℝ)) ^ (k + 1) / ((k : ℝ) + 1) + Real.log (q : ℝ)) := by
      ring
    rw [hn, abs_neg]
    apply h.trans
    exact div_le_div₀ (pow_nonneg ((abs_nonneg (1 - (q : ℝ))).trans hρ) (n + 1))
      (pow_le_pow_left₀ (abs_nonneg _) hρ _)
      (by linarith) (by linarith)
  have hp := (log_perturbation hg hq hx).trans (div_le_div_of_nonneg_right he hg.le)
  exact (abs_sub_le _ (Real.log q) _).trans (add_le_add ht hp)

end Qatlib.Foundations.FinitePrecision.ComputableInput
