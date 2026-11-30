/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativePhasePrecision
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Dyadic inputs and conditioned numerical phases

Bounded real and complex entries have finite signed dyadic encodings. Once the
codes are supplied, the rational phase algorithm consumes only their integer
numerators and precision. Its error on the original complex input separates
quantization from the rational phase calculation. Reading digits of an
arbitrary real is an input assumption.
-/

@[expose] public section

namespace Qatlib.Concepts.MatrixAccess.MatrixBackend

open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data

/-- The signed numerator obtained by rounding a real entry down to the dyadic grid. -/
noncomputable def dyadicNumerator (p : ℕ) (x : ℝ) : ℤ := ⌊x * 2 ^ p⌋

/-- The exact rational decoded from a signed numerator and a fractional bit count. -/
def dyadicValue (p : ℕ) (a : ℤ) : ℚ := (a : ℚ) / 2 ^ p

/-- For bounded real inputs the numerator lies in a finite signed interval, and the
decoded value differs from the input by less than one grid spacing. -/
theorem dyadic_quantization (p B : ℕ) (x : ℝ) (hx : |x| ≤ B) :
    dyadicNumerator p x ∈ Finset.Icc (-(B : ℤ) * 2 ^ p) ((B : ℤ) * 2 ^ p) ∧
      |x - (dyadicValue p (dyadicNumerator p x) : ℝ)| < 1 / (2 : ℝ) ^ p := by
  unfold dyadicNumerator
  have hd : (0 : ℝ) < 2 ^ p := by positivity
  have h₁ := Int.floor_le (x * (2 : ℝ) ^ p)
  have h₂ := Int.lt_floor_add_one (x * (2 : ℝ) ^ p)
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  refine ⟨Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, ?_⟩, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_right hl hd.le
  · exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_right hu hd.le)
  · rw [dyadicValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mpr h₁))]
    rw [lt_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith

/-- A pair of signed dyadic codes decoded as a complex number. -/
noncomputable def dyadicComplex (p : ℕ) (a b : ℤ) : ℂ :=
  gaussianRatComplex (dyadicValue p a, dyadicValue p b)

/-- Componentwise quantization of a bounded complex entry uses finite signed
codes and has Euclidean error less than `√2 · 2⁻ᵖ`. -/
theorem complex_dyadic_quantization (p B : ℕ) (z : ℂ) (hz : ‖z‖ ≤ B) :
    let a := dyadicNumerator p z.re
    let b := dyadicNumerator p z.im
    a ∈ Finset.Icc (-(B : ℤ) * 2 ^ p) ((B : ℤ) * 2 ^ p) ∧
    b ∈ Finset.Icc (-(B : ℤ) * 2 ^ p) ((B : ℤ) * 2 ^ p) ∧
      ‖z - dyadicComplex p a b‖ < Real.sqrt 2 / (2 : ℝ) ^ p := by
  dsimp only
  obtain ⟨ha, hRe⟩ := dyadic_quantization p B z.re ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨hb, hIm⟩ := dyadic_quantization p B z.im ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨ha, hb, ?_⟩
  have hd : (0 : ℝ) < 2 ^ p := by positivity
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hRe₂ := sq_lt_sq' (abs_lt.mp hRe).1 (abs_lt.mp hRe).2
  have hIm₂ := sq_lt_sq' (abs_lt.mp hIm).1 (abs_lt.mp hIm).2
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply, div_pow, hs]
  simp [dyadicComplex, gaussianRatComplex, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_ratCast]
  rw [div_pow, one_pow] at hRe₂ hIm₂
  simpa only [pow_two, ← add_div, show (1 : ℝ) + 1 = 2 by norm_num] using add_lt_add hRe₂ hIm₂

/-- Normalizing two nonzero complex inputs amplifies their Euclidean distance by
at most twice the reciprocal of the first input's modulus. -/
theorem phase_normalization_error (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ ≤ 2 * ‖z - w‖ / ‖z‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hzC : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
  have hwC : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
  have heq : z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ) =
      ((z - w) + (w / (‖w‖ : ℂ)) * ((‖w‖ : ℂ) - (‖z‖ : ℂ))) / (‖z‖ : ℂ) := by
    field_simp
    ring
  have hu : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw'.le, div_self hw'.ne']
  rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hz'.le]
  apply div_le_div_of_nonneg_right _ hz'.le
  apply (norm_add_le _ _).trans
  rw [norm_mul, hu, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_norm_sub_norm_le w z, norm_sub_rev w z]

/-- Computes unit-circle phase data from the supplied signed dyadic codes. -/
def dyadicPhase (p k : ℕ) (a b : ℤ) : GaussianRat :=
  nativePhasePair (dyadicValue p a) (dyadicValue p b) k

/-- A modulus lower bound gives a uniform conditioning factor for the computed
phase. The supplied digits may come from any encoder satisfying the stated
Euclidean error bound. -/
theorem dyadic_phase_error (p k : ℕ) (a b : ℤ) (z : ℂ) (r δ : ℝ)
    (hr : 0 < r) (hz : r ≤ ‖z‖) (hδ : δ < r)
    (hd : ‖z - dyadicComplex p a b‖ ≤ δ) :
    ‖gaussianRatComplex (dyadicPhase p k a b)‖ = 1 ∧
    ‖gaussianRatComplex (dyadicPhase p k a b) - z / (‖z‖ : ℂ)‖ ≤
      1 / (16 * (2 : ℝ) ^ k) + 2 * δ / r := by
  let x := dyadicValue p a
  let y := dyadicValue p b
  let w := dyadicComplex p a b
  have hz' : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz)
  have hw : w ≠ 0 := by
    intro h
    rw [show dyadicComplex p a b = 0 from h, sub_zero] at hd
    linarith
  have hxy : ¬(x = 0 ∧ y = 0) := by
    rintro ⟨hx, hy⟩
    apply hw
    change gaussianRatComplex (x, y) = 0
    rw [hx, hy]
    apply Complex.ext <;> simp [gaussianRatComplex]
  refine ⟨nativePhasePair_norm x y k, ?_⟩
  have h := nativePhasePair_error x y k
  rw [nativePhaseTarget, ite_eq_right hxy] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w / (‖w‖ : ℂ)) _).trans ?_
  apply add_le_add h
  rw [norm_sub_rev]
  refine (phase_normalization_error z w hz' hw).trans ?_
  exact div_le_div₀ (by linarith [norm_nonneg (z - w)]) (by linarith only [hd]) hr hz

/-- Combining dyadic quantization with rational phase evaluation gives a uniform
bound on each annulus `r ≤ ‖z‖ ≤ B` once the grid spacing resolves its inner radius. -/
theorem quantized_phase_error (p k B : ℕ) (r : ℝ) (hr : 0 < r)
    (hgrid : Real.sqrt 2 / (2 : ℝ) ^ p < r) :
    ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ B →
      ‖gaussianRatComplex (dyadicPhase p k (dyadicNumerator p z.re) (dyadicNumerator p z.im)) -
        z / (‖z‖ : ℂ)‖ ≤ 1 / (16 * (2 : ℝ) ^ k) + 2 * (Real.sqrt 2 / (2 : ℝ) ^ p) / r := by
  intro z hlow hhigh
  obtain ⟨_, _, he⟩ := complex_dyadic_quantization p B z hhigh
  exact (dyadic_phase_error p k _ _ z r _ hr hlow hgrid he.le).2

end Qatlib.Concepts.MatrixAccess.MatrixBackend
