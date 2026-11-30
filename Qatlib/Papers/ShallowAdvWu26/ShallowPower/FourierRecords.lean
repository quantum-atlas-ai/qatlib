/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

/-!
# Fourier records from a discrete-logarithm coset

[WuZhangZhangWangYuan2026], Lemma 5 and equations (11)–(14), applies the positive-sign
Fourier transform on both registers of the uniform state on `a - x*b = z`.
The output state is supported on `d = -x*c`, with a uniform first record `c` and
single-run invertibility probability `φ(r)/r`. The result is conditional on the
coset state, for any positive modulus, including composite moduli.

[Fixed preprint](https://arxiv.org/html/2608.15545v1#A6.SS1)
-/

@[expose] public section

open Finset

namespace Qatlib.Papers.ShallowAdvWu26.ShallowPower

variable {r : ℕ} [NeZero r]

/-- The amplitude at `(c,d)` after applying the positive-sign Fourier transform to both
registers of the normalized affine-line state on `(z+x*b,b)`. The three inverse square
roots, from the input and the two transforms, give the denominator `r*√r`. -/
noncomputable def affineLineQftAmplitude (x z c d : ZMod r) : ℂ :=
  (∑ b : ZMod r, ZMod.stdAddChar (c * (z + x * b) + d * b)) /
    ((r : ℂ) * (Real.sqrt r : ℂ))

/-- The Born mass of a pair of computational-basis records after the two transforms. -/
noncomputable def affineLineQftMass (x z c d : ZMod r) : ℝ :=
  ‖affineLineQftAmplitude x z c d‖ ^ 2

/-- A complete cyclic character sum vanishes for a nonzero frequency. -/
private theorem sum_stdAddChar_mul (t : ZMod r) :
    (∑ b : ZMod r, ZMod.stdAddChar (t * b)) = if t = 0 then (r : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar r h)

/-- A record has nonzero amplitude only at the frequency `d = -x*c`. On this line
the remaining phase is `exp(2πi*c*z/r)`, divided by `√r`. -/
theorem affine_line_qft_amplitude_eq (x z c d : ZMod r) :
    affineLineQftAmplitude x z c d =
      if d = -(x * c) then ZMod.stdAddChar (c * z) / (Real.sqrt r : ℂ) else 0 := by
  unfold affineLineQftAmplitude
  have hphase (b : ZMod r) :
      c * (z + x * b) + d * b = c * z + (x * c + d) * b := by ring
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  simp only [hphase, AddChar.map_add_eq_mul, ← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases hd : d = -(x * c)
  · rw [hd, add_neg_cancel, ite_eq_left rfl, ite_eq_left rfl,
      mul_comm (r : ℂ) (Real.sqrt r : ℂ)]
    exact mul_div_mul_right _ _ hr
  · have hne : x * c + d ≠ 0 := by
      intro h
      apply hd
      calc
        d = -(x * c) + (x * c + d) := by ring
        _ = -(x * c) := by rw [h, add_zero]
    simp [hd, hne]

/-- The joint Born law is the uniform law on the support line, independent of the
measured coset label `z`. -/
theorem affine_line_qft_mass_eq (x z c d : ZMod r) :
    affineLineQftMass x z c d = if d = -(x * c) then (r : ℝ)⁻¹ else 0 := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  by_cases hd : d = -(x * c)
  · simp only [affineLineQftMass, affine_line_qft_amplitude_eq, hd, ite_true, norm_div,
      ZMod.stdAddChar_apply, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow, Real.sq_sqrt hr]
  · simp [affineLineQftMass, affine_line_qft_amplitude_eq, hd]

/-- Summing the actual joint law over the second register gives a uniform first
record. For each first record the unique possible second record is `-x*c`. -/
theorem affine_line_qft_first_record (x z c : ZMod r) :
    (∑ d : ZMod r, affineLineQftMass x z c d) = (r : ℝ)⁻¹ := by
  simp [affine_line_qft_mass_eq]

/-- The first-record law is normalized. -/
theorem affine_line_qft_mass_sum (x z : ZMod r) :
    (∑ c : ZMod r, ∑ d : ZMod r, affineLineQftMass x z c d) = 1 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  simp [affine_line_qft_first_record, ZMod.card, nsmul_eq_mul, hr]

/-- Summing the measured first-record law over residues whose values are coprime
to `r` gives the exact invertibility probability in Lemma 5. -/
theorem affine_line_qft_coprime_probability (x z : ZMod r) :
    (∑ c : {c : ZMod r // Nat.Coprime c.val r},
        ∑ d : ZMod r, affineLineQftMass x z c d) = (r.totient : ℝ) / r := by
  have hcard : Fintype.card {c : ZMod r // Nat.Coprime c.val r} = r.totient := by
    rw [← Fintype.card_congr ZMod.unitsEquivCoprime, ZMod.card_units_eq_totient]
  simp [affine_line_qft_first_record, hcard, nsmul_eq_mul, div_eq_mul_inv]

/-- A positive-mass record with invertible first coordinate recovers the secret
by negating the second coordinate and multiplying by the inverse first coordinate. -/
theorem secret_eq_of_invertible_qft_record (x z d : ZMod r) (c : (ZMod r)ˣ)
    (h : 0 < affineLineQftMass x z (c : ZMod r) d) :
    x = -d * (↑c⁻¹ : ZMod r) := by
  have hd : d = -(x * (c : ZMod r)) := by
    by_contra hne
    simp [affine_line_qft_mass_eq, hne] at h
  rw [hd, neg_neg, mul_assoc, c.mul_inv, mul_one]

end Qatlib.Papers.ShallowAdvWu26.ShallowPower
