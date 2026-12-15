/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Rat.Floor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Computability.Partrec
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Certified dyadic inputs and rounded arithmetic

A name for a real number supplies a signed numerator on each binary grid, with a proof of
its error. Complex input uses two such names and is measured in the complex modulus.
The arithmetic kernels read finite rational data. Their error estimates separate the input
uncertainty from rounding and expose the magnitude and separation assumptions.
The cost theorems charge the integer primitives in explicit same-grid multiplication and
division with a positive divisor. Input production and end-to-end evaluation costs are
outside this model.
-/

namespace Qatlib.Foundations.FinitePrecision.ComputableInput

/-- Denominator of the grid with `p` fractional bits. -/
def grid (p : ℕ) : ℕ := 2 ^ p

/-- Interprets a signed numerator on the grid as a rational. -/
def decode (p : ℕ) (a : ℤ) : ℚ := (a : ℚ) / grid p

/-- Rounds a rational down to its signed grid numerator. -/
def roundDown (p : ℕ) (q : ℚ) : ℤ := ⌊q * grid p⌋

/-- The error allowance of a single rounding at precision `p`. -/
noncomputable def radius (p : ℕ) : ℝ := 1 / (grid p : ℝ)

/-- Each binary grid has strictly positive denominator. -/
theorem grid_pos (p : ℕ) : 0 < grid p := by
  unfold grid
  positivity

/-- Decoding into the reals divides the integer numerator by the same grid denominator. -/
theorem decode_cast (p : ℕ) (a : ℤ) : (decode p a : ℝ) = (a : ℝ) / (grid p : ℝ) := by
  simp [decode]

/-- Rounding down encloses the original rational in one closed grid cell. -/
theorem round_down_bounds (p : ℕ) (q : ℚ) :
    (decode p (roundDown p q) : ℝ) ≤ q ∧
      (q : ℝ) ≤ (decode p (roundDown p q) : ℝ) + radius p := by
  have h : (0 : ℝ) < grid p := by exact_mod_cast grid_pos p
  have hlo := Int.floor_le (q * (grid p : ℚ))
  have hhi := Int.lt_floor_add_one (q * (grid p : ℚ))
  constructor
  · rw [decode_cast, div_le_iff₀ h]
    exact_mod_cast hlo
  · rw [decode_cast, radius, ← add_div, le_div_iff₀ h]
    exact_mod_cast hhi.le

/-- A signed binary approximation procedure with a verified error at every requested precision. -/
structure RealName (x : ℝ) where
  numerator : ℕ → ℤ
  error : ∀ p, |(decode p (numerator p) : ℝ) - x| ≤ radius p

/-- A bound on the magnitude plus the error allowance controls the size of the
sample numerator by the number of fractional bits plus the magnitude budget. -/
theorem RealName.numerator_bits_le {x : ℝ} (a : RealName x) (p m : ℕ)
    (hm : |x| + radius p < (2 : ℝ) ^ m) :
    (a.numerator p).natAbs.size ≤ p + m := by
  have hD : (0 : ℝ) < grid p := by exact_mod_cast grid_pos p
  have h := abs_add_le ((decode p (a.numerator p) : ℝ) - x) x
  rw [sub_add_cancel] at h
  have hq := (h.trans (add_le_add_left (a.error p) |x|)).trans_lt
    (by simpa only [add_comm] using hm)
  rw [decode_cast, abs_div, abs_of_pos hD, ← Int.cast_abs, ← Nat.cast_natAbs] at hq
  have hb := (div_lt_iff₀ hD).mp hq
  apply Nat.size_le.mpr
  have hs : (2 : ℝ) ^ m * grid p = (2 : ℝ) ^ (p + m) := by
    rw [grid, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm]
  rw [hs] at hb
  exact_mod_cast hb

/-- An effective real input has a total computable producer of two natural counters.
Their signed difference is the certified grid numerator. -/
structure EffectiveRealName (x : ℝ) where
  produce : ℕ → ℕ × ℕ
  computable_produce : Computable produce
  error : ∀ p, |(decode p ((produce p).1 - (produce p).2 : ℤ) : ℝ) - x| ≤ radius p

/-- The approximation procedure underlying an effective real input. -/
def EffectiveRealName.toRealName {x : ℝ} (a : EffectiveRealName x) : RealName x where
  numerator p := (a.produce p).1 - (a.produce p).2
  error := a.error

/-- An integer has an effective exact dyadic name, with separate nonnegative counters. -/
def integerName (a : ℤ) : EffectiveRealName (a : ℝ) where
  produce p := (a.toNat * grid p, (-a).toNat * grid p)
  computable_produce := by
    have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
      Primrec₂.unpaired'.1 Nat.Primrec.pow
    have hg : Primrec grid := hp.comp (Primrec.const 2) Primrec.id
    exact ((Primrec.nat_mul.comp (Primrec.const a.toNat) hg).pair
      (Primrec.nat_mul.comp (Primrec.const (-a).toNat) hg)).to_comp
  error p := by
    have ha : (a.toNat : ℤ) - ((-a).toNat : ℤ) = a := by omega
    have hD : (grid p : ℝ) ≠ 0 := by exact_mod_cast (grid_pos p).ne'
    have hr : 0 ≤ radius p := by unfold radius; positivity
    rw [decode_cast]
    push_cast
    have haR : (a.toNat : ℝ) - ((-a).toNat : ℝ) = a := by exact_mod_cast ha
    rw [← sub_mul, haR, mul_div_cancel_right₀ _ hD, sub_self, abs_zero]
    exact hr

/-- A complex input given by certified procedures for its real and imaginary coordinates. -/
structure ComplexName (z : ℂ) where
  real : RealName z.re
  imag : RealName z.im

/-- Both coordinates of an effective complex input have total computable producers. -/
structure EffectiveComplexName (z : ℂ) where
  real : EffectiveRealName z.re
  imag : EffectiveRealName z.im

/-- A rational input gives a certified procedure on all binary grids. -/
def rationalName (q : ℚ) : RealName (q : ℝ) where
  numerator p := roundDown p q
  error p := by
    obtain ⟨hl, hu⟩ := round_down_bounds p q
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith

/-- Coordinate uncertainty propagates to complex Euclidean error with constant two. -/
theorem ComplexName.norm_error {z : ℂ} (a : ComplexName z) (p : ℕ) :
    ‖Complex.mk (decode p (a.real.numerator p)) (decode p (a.imag.numerator p)) - z‖ ≤
      2 * radius p := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |(decode p (a.real.numerator p) : ℝ) - z.re| +
    |(decode p (a.imag.numerator p) : ℝ) - z.im| ≤ _
  linarith [a.real.error p, a.imag.error p]

/-- Rounding the sum of two rational approximations to a target grid. -/
def addDown (p : ℕ) (a b : ℚ) : ℤ := roundDown p (a + b)

/-- Rounding the product of two rational approximations to a target grid. -/
def mulDown (p : ℕ) (a b : ℚ) : ℤ := roundDown p (a * b)

/-- Rounding a rational quotient to a target grid. Correctness requires a separated divisor. -/
def divDown (p : ℕ) (a b : ℚ) : ℤ := roundDown p (a / b)

/-- The executable rational endpoints for a rounded center and an error allowance
before rounding. -/
def intervalEndpoints (p : ℕ) (center : ℤ) (error : ℚ) : ℚ × ℚ :=
  (decode p center - error, decode p center + error + (1 : ℚ) / grid p)

/-- An error bound around a rational center gives a closed enclosure around the rounded center. -/
theorem rounded_interval (p : ℕ) (q : ℚ) {x e : ℝ} (h : |(q : ℝ) - x| ≤ e) :
    (decode p (roundDown p q) : ℝ) - e ≤ x ∧
      x ≤ (decode p (roundDown p q) : ℝ) + e + radius p := by
  obtain ⟨hl, hu⟩ := round_down_bounds p q
  obtain ⟨he₁, he₂⟩ := abs_le.mp h
  constructor <;> linarith

/-- The executable rational endpoints enclose the target when the rational
pre-rounding error allowance has been certified. -/
theorem interval_endpoints_correct (p : ℕ) (q e : ℚ) {x : ℝ}
    (h : |(q : ℝ) - x| ≤ (e : ℝ)) :
    let bounds := intervalEndpoints p (roundDown p q) e
    (bounds.1 : ℝ) ≤ x ∧ x ≤ (bounds.2 : ℝ) := by
  simpa [intervalEndpoints, radius] using rounded_interval p q h

/-- For addition, the two input radii add before the final rounding. -/
theorem add_down_interval (p : ℕ) (a b : ℚ) {x y e f : ℝ}
    (ha : |(a : ℝ) - x| ≤ e) (hb : |(b : ℝ) - y| ≤ f) :
    (decode p (addDown p a b) : ℝ) - (e + f) ≤ x + y ∧
      x + y ≤ (decode p (addDown p a b) : ℝ) + (e + f) + radius p := by
  apply rounded_interval
  rw [Rat.cast_add, show (a : ℝ) + b - (x + y) = (a - x) + (b - y) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

/-- Product error is bounded using magnitudes of the first approximation and second exact input. -/
theorem mul_down_interval (p : ℕ) (a b : ℚ) {x y e f A B : ℝ}
    (ha : |(a : ℝ) - x| ≤ e) (hb : |(b : ℝ) - y| ≤ f)
    (hA : |(a : ℝ)| ≤ A) (hB : |y| ≤ B) :
    (decode p (mulDown p a b) : ℝ) - (A * f + B * e) ≤ x * y ∧
      x * y ≤ (decode p (mulDown p a b) : ℝ) + (A * f + B * e) + radius p := by
  apply rounded_interval
  rw [Rat.cast_mul, show (a : ℝ) * b - x * y = a * (b - y) + y * (a - x) by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA))
    (mul_le_mul hB ha (abs_nonneg _) ((abs_nonneg _).trans hB))

/-- A lower bound on the exact divisor and a half-gap input error bound protect both
denominators in the quotient comparison, for either sign of the divisor. -/
theorem div_down_interval (p : ℕ) (a b : ℚ) {x y e f A g : ℝ}
    (ha : |(a : ℝ) - x| ≤ e) (hb : |(b : ℝ) - y| ≤ f) (hA : |x| ≤ A)
    (hg : 0 < g) (hy : 2 * g ≤ |y|) (hf : f ≤ g) :
    (decode p (divDown p a b) : ℝ) - (e / g + A * f / (g * (2 * g))) ≤ x / y ∧
      x / y ≤ (decode p (divDown p a b) : ℝ) +
        (e / g + A * f / (g * (2 * g))) + radius p := by
  have htri := abs_add_le (y - (b : ℝ)) (b : ℝ)
  rw [sub_add_cancel, abs_sub_comm] at htri
  have hbmag : g ≤ |(b : ℝ)| := by linarith
  have hbne : (b : ℝ) ≠ 0 := by intro h; simp [h] at hbmag; linarith
  have hyne : y ≠ 0 := by intro h; simp [h] at hy; linarith
  apply rounded_interval
  rw [Rat.cast_div, show (a : ℝ) / b - x / y =
      (a - x) / b + x * (y - b) / (b * y) by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hg hbmag
  · rw [abs_div, abs_mul, abs_mul, abs_sub_comm y]
    have hnum := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
    have hden := mul_le_mul hbmag hy (by positivity : 0 ≤ 2 * g)
      ((abs_nonneg _ : 0 ≤ |(b : ℝ)|))
    exact div_le_div₀ ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hnum)
      hnum (by positivity) hden

/-- Operand charge for one signed integer primitive in the quadratic schoolbook model.
The two extra bits allow for signs. -/
def integerPrimitiveCharge (a b : ℕ) : ℕ := (a + b + 2) ^ 2

/-- Same-grid multiplication with one integer multiplication and one integer division.
The charge uses quadratic schoolbook costs for the two integer primitives. -/
def paidDyadicMul (p : ℕ) (a b : ℤ) : ℤ × ℕ :=
  let product := a * b
  (product / (grid p : ℤ),
    integerPrimitiveCharge a.natAbs.size b.natAbs.size +
      integerPrimitiveCharge product.natAbs.size (grid p).size)

/-- Same-grid division for a positive integer divisor, with quadratic schoolbook
charges for the scaling multiplication and the quotient. -/
def paidDyadicDiv (p : ℕ) (a : ℤ) (b : ℕ) : ℤ × ℕ :=
  let scaled := a * (grid p : ℤ)
  (scaled / (b : ℤ),
    integerPrimitiveCharge a.natAbs.size (grid p).size +
      integerPrimitiveCharge scaled.natAbs.size b.size)

/-- The magnitude of a signed product uses at most the sum of the operand bit widths. -/
theorem product_bits_le (a b : ℤ) :
    (a * b).natAbs.size ≤ a.natAbs.size + b.natAbs.size := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  exact (Nat.mul_le_mul_right b.natAbs (Nat.size_le.mp le_rfl).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp le_rfl) (by positivity))

/-- The charged product agrees with rational rounding and has a uniform quadratic charge
in the sum of the two input bit widths and the grid-denominator bit width. -/
theorem paid_dyadic_mul_spec (p : ℕ) (a b : ℤ) :
    (paidDyadicMul p a b).1 = mulDown p (decode p a) (decode p b) ∧
      (paidDyadicMul p a b).2 ≤
        2 * (a.natAbs.size + b.natAbs.size + (grid p).size + 2) ^ 2 := by
  constructor
  · unfold paidDyadicMul mulDown roundDown decode
    dsimp only
    rw [← Rat.floor_intCast_div_natCast, Int.cast_mul]
    have hD : (grid p : ℚ) ≠ 0 := by exact_mod_cast (grid_pos p).ne'
    congr 1
    field_simp
  · let W := a.natAbs.size + b.natAbs.size + (grid p).size + 2
    have h₁ : a.natAbs.size + b.natAbs.size + 2 ≤ W := by dsimp [W]; omega
    have h₂ : (a * b).natAbs.size + (grid p).size + 2 ≤ W := by
      have := product_bits_le a b
      dsimp [W]
      omega
    simp only [paidDyadicMul, integerPrimitiveCharge]
    calc
      _ ≤ W ^ 2 + W ^ 2 := Nat.add_le_add (Nat.pow_le_pow_left h₁ _) (Nat.pow_le_pow_left h₂ _)
      _ = _ := by ring

/-- The charged quotient agrees with rational rounding for a positive divisor, with a
uniform quadratic charge in the signed dividend, divisor, and grid-denominator bit widths. -/
theorem paid_dyadic_div_spec (p : ℕ) (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (paidDyadicDiv p a b).1 = divDown p (decode p a) (decode p b) ∧
      (paidDyadicDiv p a b).2 ≤
        2 * (a.natAbs.size + b.size + (grid p).size + 2) ^ 2 := by
  constructor
  · unfold paidDyadicDiv divDown roundDown decode
    dsimp only
    rw [← Rat.floor_intCast_div_natCast, Int.cast_mul]
    push_cast
    have hD : (grid p : ℚ) ≠ 0 := by exact_mod_cast (grid_pos p).ne'
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    congr 1
    field_simp
  · let W := a.natAbs.size + b.size + (grid p).size + 2
    have h₁ : a.natAbs.size + (grid p).size + 2 ≤ W := by dsimp [W]; omega
    have h₂ : (a * (grid p : ℤ)).natAbs.size + b.size + 2 ≤ W := by
      have hw := product_bits_le a (grid p : ℤ)
      simp only [Int.natAbs_natCast] at hw
      dsimp [W]
      omega
    simp only [paidDyadicDiv, integerPrimitiveCharge]
    calc
      _ ≤ W ^ 2 + W ^ 2 := Nat.add_le_add (Nat.pow_le_pow_left h₁ _) (Nat.pow_le_pow_left h₂ _)
      _ = _ := by ring

end Qatlib.Foundations.FinitePrecision.ComputableInput
