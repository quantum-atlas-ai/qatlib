/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SpectralReadout.OffGridPhaseReadout
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Quantitative single-bin bounds for the relative counter
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Frequency

open Real (pi sqrt)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath

variable {P : ℕ}

/-- The cubic lower Taylor polynomial is valid on the full positive half-line. -/
theorem sine_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
  have hd (t : ℝ) : HasDerivAt f (Real.cos t - 1 + t ^ 2 / 2) t := by
    convert! ((Real.hasDerivAt_sin t).sub (hasDerivAt_id' t)).add
      ((hasDerivAt_pow 3 t).div_const 6) using 1
    norm_num
    ring
  have hm : Monotone f :=
    monotone_of_hasDerivAt_nonneg hd (fun t => by
      change 0 ≤ Real.cos t - 1 + t ^ 2 / 2
      linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
  have h := hm hx
  simp only [f, Real.sin_zero] at h
  linarith

/-- A point at zero frequency distance has all the kernel mass. -/
theorem at_grid (φ : ℝ) (z : Fin P) (he : (P : ℝ) * φ = z.val) :
    ‖qpeKernel P φ z‖ ^ 2 = 1 := by
  have hp : 0 < P := (Nat.zero_le z.val).trans_lt z.isLt
  have hf : φ = z.val / (P : ℝ) := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  rw [hf, (offgrid_phase_geometric_and_periodic P φ z hp).2.2 z]
  simp [Qatlib.Foundations.PureStateMath.Ket]

/-- A direct lower bound at a nonzero offset, with no small-angle approximation in
the denominator of the underlying Fourier kernel. -/
theorem offset (φ : ℝ) (z : Fin P) {r : ℝ}
    (he : (P : ℝ) * φ - z.val = r) (hne : r ≠ 0) :
    Real.sin (pi * r) ^ 2 / (pi ^ 2 * r ^ 2) ≤ ‖qpeKernel P φ z‖ ^ 2 := by
  have hp : 0 < P := (Nat.zero_le z.val).trans_lt z.isLt
  refine qpeKernel_neighbour_lower P φ z hp (z.val : ℤ) 0 r r ?_ ?_ hne
  · push_cast; linarith
  · push_cast
    field_simp
    linarith

/-- A single label near the peak carries at least the indicated cubic estimate of mass. -/
theorem single (φ : ℝ) (z : Fin P) (d : ℝ)
    (hd : |(P : ℝ) * φ - z.val| ≤ d) (hu : d ≤ 2 / 5) :
    (1 - (22 / 7 * d) ^ 2 / 6) ^ 2 ≤ ‖qpeKernel P φ z‖ ^ 2 := by
  let r := (P : ℝ) * φ - z.val
  have hl : 0 ≤ d := (abs_nonneg _).trans hd
  have hb : 0 ≤ 1 - (22 / 7 * d) ^ 2 / 6 := by
    nlinarith [pow_le_pow_left₀ hl hu 2]
  by_cases he : r = 0
  · rw [at_grid φ z (sub_eq_zero.mp he)]
    exact pow_le_one₀ hb (by linarith [sq_nonneg (22 / 7 * d)])
  have hp : 0 < pi * |r| := mul_pos Real.pi_pos (abs_pos.mpr he)
  have hh : pi * |r| ≤ 22 / 7 * d :=
    mul_le_mul (by linarith [Real.pi_lt_d4]) hd (abs_nonneg _) (by norm_num)
  have hs : (1 - (22 / 7 * d) ^ 2 / 6) * (pi * |r|) ≤ Real.sin (pi * |r|) := by
    refine le_trans ?_ (sine_cubic hp.le)
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hh 2) hp.le]
  have hs' := pow_le_pow_left₀ (mul_nonneg hb hp.le) hs 2
  rw [mul_pow, mul_pow pi, sq_abs] at hs'
  have ha : Real.sin (pi * |r|) ^ 2 = Real.sin (pi * r) ^ 2 := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, mul_neg, Real.sin_neg, neg_sq]
  rw [ha] at hs'
  exact le_trans ((le_div_iff₀ (by positivity : 0 < pi ^ 2 * r ^ 2)).mpr hs')
    (offset φ z rfl he)

/-- At distance at most `0.283`, a single bin is already enough for the last call. -/
theorem near_mass (φ : ℝ) (z : Fin P) (hd : |(P : ℝ) * φ - z.val| ≤ 283 / 1000) :
    753 / 1000 ≤ ‖qpeKernel P φ z‖ ^ 2 :=
  le_trans (by norm_num) (single φ z (283 / 1000) hd (by norm_num))

end Qatlib.Papers.QCounting98.MainResults.Frequency
