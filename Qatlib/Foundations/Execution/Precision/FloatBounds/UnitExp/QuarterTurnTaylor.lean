/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Precision.FloatBounds.UnitExp.DyadicPi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity

/-!
# Unit exponentials by rational quarter-turn reduction

Reduce a rational input in turns to a centered interval of radius one eighth.
Multiply by twice the dyadic π literal, evaluate the degree-nineteen Taylor
polynomial over rational real and imaginary coordinates, and undo the reduction
with exact sign changes and swaps. The error is measured in complex modulus.
The evaluation uses exact rational operations, including divisions by factorials.
An additional input-formation bound can be propagated from any separately
certified arithmetic backend.
-/

@[expose] public section

namespace Qatlib.Foundations.FloatBounds.UnitExp

/-- The complex number represented by a pair of rational coordinates. -/
def toComplex (z : ℚ × ℚ) : ℂ := ⟨z.1, z.2⟩

/-- The power `(i y)^n` computed by rational multiplications and sign changes. -/
def imaginaryPower (y : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 =>
    let p := imaginaryPower y n
    (-y * p.2, y * p.1)

/-- The first `n` Taylor terms for the imaginary argument `i y`, evaluated over ℚ. -/
def taylorPair (y : ℚ) (n : ℕ) : ℚ × ℚ :=
  (∑ j ∈ Finset.range n, (imaginaryPower y j).1 / j.factorial,
   ∑ j ∈ Finset.range n, (imaginaryPower y j).2 / j.factorial)

/-- The rational power recurrence represents complex powers of the imaginary argument. -/
private theorem to_complex_imaginary_power (y : ℚ) (n : ℕ) :
    toComplex (imaginaryPower y n) = (Complex.I * (y : ℂ)) ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [toComplex, imaginaryPower]
  | succ n ih =>
    rw [pow_succ', ← ih]
    apply Complex.ext <;> simp [imaginaryPower, toComplex, Complex.mul_re, Complex.mul_im]

/-- Casting a rational Taylor evaluation gives the corresponding complex partial sum. -/
theorem to_complex_taylor_pair (y : ℚ) (n : ℕ) :
    toComplex (taylorPair y n) =
      ∑ j ∈ Finset.range n, (Complex.I * (y : ℂ)) ^ j / j.factorial := by
  have h (j : ℕ) :
      toComplex ((imaginaryPower y j).1 / j.factorial, (imaginaryPower y j).2 / j.factorial) =
        (Complex.I * (y : ℂ)) ^ j / j.factorial := by
    rw [← to_complex_imaginary_power, Complex.div_natCast]
    simp [toComplex]
  simp_rw [← h]
  apply Complex.ext <;> simp [toComplex, taylorPair]

/-- Rotation by an integral number of quarter turns via rational sign changes and swaps. -/
def quarterRotate (k : ℤ) (z : ℚ × ℚ) : ℚ × ℚ :=
  match k % 4 with
  | 0 => z
  | 1 => (-z.2, z.1)
  | 2 => (-z.1, -z.2)
  | _ => (z.2, -z.1)

/-- Rational quarter-turn rotation represents multiplication by the corresponding power of i. -/
theorem to_complex_quarter_rotate (k : ℤ) (z : ℚ × ℚ) :
    toComplex (quarterRotate k z) = Complex.I ^ k * toComplex z := by
  have hmod := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
  have hc : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rw [Complex.I_zpow_eq_zpow_mod k]
  rcases hc with h | h | h | h
  · simp [quarterRotate, h]
  · apply Complex.ext <;> simp [quarterRotate, h, toComplex, Complex.mul_re, Complex.mul_im]
  · rw [h, zpow_ofNat, Complex.I_sq]
    apply Complex.ext <;> simp [quarterRotate, h, toComplex]
  · rw [h, zpow_ofNat, Complex.I_pow_three]
    apply Complex.ext <;> simp [quarterRotate, h, toComplex, Complex.mul_re, Complex.mul_im]

/-- Nearest quarter-turn index, with half-integer ties rounded toward positive infinity. -/
def quarterIndex (x : ℚ) : ℤ := ⌊4 * x + 1 / 2⌋

/-- The signed remainder after subtracting the nearest quarter turn. -/
def reducedTurns (x : ℚ) : ℚ := x - (quarterIndex x : ℚ) / 4

/-- Quarter-turn reduction leaves at most one eighth of a turn in absolute value. -/
theorem abs_reduced_turns_le (x : ℚ) : |reducedTurns x| ≤ 1 / 8 := by
  rw [abs_le, reducedTurns, quarterIndex]
  constructor
  · linarith [Int.floor_le (4 * x + 1 / 2)]
  · linarith [Int.lt_floor_add_one (4 * x + 1 / 2)]

/-- The angle fed to the polynomial, using the exact stored dyadic π literal. -/
def reducedAngle (x : ℚ) : ℚ := 2 * dyadicPi * reducedTurns x

/-- The executable degree-nineteen rational approximation to `exp(2π i x)`. -/
def approxTurns (x : ℚ) : ℚ × ℚ :=
  quarterRotate (quarterIndex x) (taylorPair (reducedAngle x) 20)

/-- The exact unit phase at an input angle in radians. -/
noncomputable def phase (y : ℝ) : ℂ := Complex.exp (Complex.I * (y : ℂ))

/-- Unit phases have modulus one. -/
theorem norm_phase (y : ℝ) : ‖phase y‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal y

/-- Unit phase is one-Lipschitz from radian distance to complex modulus. -/
theorem norm_phase_sub_phase_le (x y : ℝ) : ‖phase x - phase y‖ ≤ |x - y| := by
  have h : phase x - phase y = phase y * (phase (x - y) - 1) := by
    rw [mul_sub, mul_one]
    unfold phase
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_phase, one_mul]
  simpa only [phase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

/-- The phase of a rational input splits into a quarter rotation and a reduced phase. -/
private theorem phase_reduce (x : ℚ) :
    phase (2 * Real.pi * (x : ℝ)) = Complex.I ^ quarterIndex x *
      phase (2 * Real.pi * (reducedTurns x : ℝ)) := by
  have hi : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  have hiz : Complex.I ^ quarterIndex x =
      Complex.exp ((quarterIndex x : ℂ) * ((Real.pi / 2 : ℝ) * Complex.I)) := by
    rw [Complex.exp_int_mul, hi]
  unfold phase
  rw [hiz, ← Complex.exp_add]
  congr 1
  simp only [reducedTurns, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  push_cast
  ring

/-- An angle of magnitude at most `4/5` has degree-nineteen Taylor error below `10⁻¹⁹`. -/
theorem taylor_pair_error (y : ℚ) (hy : |(y : ℝ)| ≤ 4 / 5) :
    ‖phase (y : ℝ) - toComplex (taylorPair y 20)‖ < 1 / 10 ^ 19 := by
  rw [phase, to_complex_taylor_pair]
  have hn : ‖Complex.I * (y : ℂ)‖ = |(y : ℝ)| := by
    rw [← Complex.ofReal_ratCast, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have h := Complex.exp_bound' (x := Complex.I * ((y : ℝ) : ℂ)) (n := 20) (by
    rw [Complex.ofReal_ratCast, hn]
    norm_num
    linarith)
  rw [Complex.ofReal_ratCast, hn] at h
  calc
    _ ≤ |(y : ℝ)| ^ 20 / (Nat.factorial 20 : ℝ) * 2 := h
    _ ≤ (4 / 5 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) * 2 := by gcongr
    _ < _ := by norm_num [Nat.factorial]

/-- Uniform complex-modulus error below `10⁻¹⁶` on all rational inputs in turns. -/
theorem approx_turns_error (x : ℚ) :
    ‖phase (2 * Real.pi * (x : ℝ)) - toComplex (approxTurns x)‖ < 1 / 10 ^ 16 := by
  have hr : |(reducedTurns x : ℝ)| ≤ 1 / 8 := by
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).2 (abs_reduced_turns_le x)
  have hd : |(dyadicPi : ℝ)| ≤ 16 / 5 := by norm_num [dyadicPi]
  have hy : |(reducedAngle x : ℝ)| ≤ 4 / 5 := by
    simp only [reducedAngle, Rat.cast_mul, Rat.cast_ofNat, abs_mul, abs_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 : ℝ) * (16 / 5) * (1 / 8) := by gcongr
      _ = _ := by norm_num
  have ha : |2 * Real.pi * (reducedTurns x : ℝ) - (reducedAngle x : ℝ)| <
      1 / (2 * 10 ^ 16) := by
    push_cast [reducedAngle]
    rw [show 2 * Real.pi * (reducedTurns x : ℝ) -
        2 * (dyadicPi : ℝ) * (reducedTurns x : ℝ) =
        2 * (Real.pi - (dyadicPi : ℝ)) * (reducedTurns x : ℝ) by ring,
      abs_mul, abs_mul, abs_of_pos dyadic_pi_deficit.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (Real.pi - (dyadicPi : ℝ)) * (1 / 8) :=
        mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num) dyadic_pi_deficit.1.le)
      _ < _ := by linarith [dyadic_pi_deficit.2]
  rw [phase_reduce, approxTurns, to_complex_quarter_rotate, ← mul_sub, norm_mul]
  simp only [norm_zpow, Complex.norm_I, one_zpow, one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (phase (reducedAngle x : ℝ)) _).trans_lt ?_
  have hphase := (norm_phase_sub_phase_le (2 * Real.pi * (reducedTurns x : ℝ))
    (reducedAngle x : ℝ)).trans_lt ha
  linarith [taylor_pair_error (reducedAngle x) hy]

/-- A uniform input error bound in turns propagates with factor seven, in addition to the
uniform rational evaluation error. -/
theorem approx_turns_formed_error (δ : ℝ) {x : ℝ} {stored : ℚ}
    (h : |x - (stored : ℝ)| ≤ δ) :
    ‖phase (2 * Real.pi * x) - toComplex (approxTurns stored)‖ < 7 * δ + 1 / 10 ^ 16 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (phase (2 * Real.pi * (stored : ℝ))) _).trans_lt ?_
  have hb := norm_phase_sub_phase_le (2 * Real.pi * x) (2 * Real.pi * (stored : ℝ))
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hb
  have hp : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d20]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have hmul : 2 * Real.pi * |x - (stored : ℝ)| ≤ 7 * δ := by gcongr
  linarith [hb.trans hmul, approx_turns_error stored]

end Qatlib.Foundations.FloatBounds.UnitExp
