/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Discrete readout for the generalized Grover recurrence

The real-time maximum in [BihamEtAl2001], Section IV, determines a natural iteration count
once a nonnegative rational estimate of a peak time is supplied. The error bound applies
to the marked probability of the iterated generalized Grover step under the sinusoidal
readout hypothesis. A second schedule only needs an estimate of the half-period and
works for arbitrary phase. Neither schedule computes spectral data.
-/

@[expose] public section

namespace Qatlib.Papers.RecurGrover00.MainResults

open Qatlib.Papers.RecurGrover00.MainResults

/-- Readout after exactly `n` applications of the generalized Grover step, each containing
one marked phase query. -/
noncomputable def markedReadout {M U : Type*} [Fintype M] [Fintype U]
    (β γ : ℝ) (η a : StateIndex M U → ℂ) (n : ℕ) : ℝ :=
  weightK ((groverStep β γ η)^[n] a)

/-- Nearest natural iteration for a nonnegative rational estimate, breaking ties upward. -/
def roundedReadout (q : ℚ) : ℕ := ⌊q + 1 / 2⌋₊

/-- Rounding adds at most half an iteration to the error in a nonnegative rational estimate. -/
theorem rounded_readout_error (q : ℚ) (T ε : ℝ) (hq : 0 ≤ q)
    (hestimate : |(q : ℝ) - T| ≤ ε) :
    |(roundedReadout q : ℝ) - T| ≤ 1 / 2 + ε := by
  have hlo := Nat.floor_le (show 0 ≤ q + 1 / 2 by positivity)
  have hhi := Nat.lt_floor_add_one (q + 1 / 2)
  change (roundedReadout q : ℚ) ≤ q + 1 / 2 at hlo
  change q + 1 / 2 < (roundedReadout q : ℚ) + 1 at hhi
  have hlo' : (roundedReadout q : ℝ) ≤ (q : ℝ) + 1 / 2 := by
    simpa only [Rat.cast_natCast, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).2 hlo
  have hhi' : (q : ℝ) + 1 / 2 < (roundedReadout q : ℝ) + 1 := by
    simpa only [Rat.cast_natCast, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using (Rat.cast_lt (K := ℝ)).2 hhi
  have hround : |(roundedReadout q : ℝ) - (q : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |(roundedReadout q : ℝ) - T| ≤
        |(roundedReadout q : ℝ) - (q : ℝ)| + |(q : ℝ) - T| := by
      convert abs_add_le ((roundedReadout q : ℝ) - (q : ℝ)) ((q : ℝ) - T) using 2
      ring
    _ ≤ 1 / 2 + ε := add_le_add hround hestimate

/-- At the rationally rounded query count, actual marked readout loses at most
`2 * Δ * ω ^ 2 * (1 / 2 + ε) ^ 2` from the real-time peak. -/
theorem rounded_peak_readout {M U : Type*} [Fintype M] [Fintype U]
    (β γ : ℝ) (η a : StateIndex M U → ℂ) (P Δ φ ω T ε : ℝ) (q : ℚ)
    (hsinusoid : ∀ n : ℕ, markedReadout β γ η a n = P - Δ * Real.cos (2 * (ω * n + φ)))
    (hΔ : 0 ≤ Δ) (hpeak : 2 * (ω * T + φ) = Real.pi) (hq : 0 ≤ q)
    (hestimate : |(q : ℝ) - T| ≤ ε) :
    P + Δ - 2 * Δ * ω ^ 2 * (1 / 2 + ε) ^ 2 ≤
      markedReadout β γ η a (roundedReadout q) := by
  let e : ℝ := (roundedReadout q : ℝ) - T
  have he : |e| ≤ 1 / 2 + ε := rounded_readout_error q T ε hq hestimate
  have hphase : 2 * (ω * (roundedReadout q : ℕ) + φ) = 2 * (ω * e) + Real.pi := by
    dsimp [e]
    linarith only [hpeak]
  have hsin0 := Real.abs_sin_sub_sin_le (ω * e) 0
  rw [Real.sin_zero, sub_zero, sub_zero, abs_mul] at hsin0
  have hsin : |Real.sin (ω * e)| ≤ |ω| * (1 / 2 + ε) :=
    hsin0.trans (mul_le_mul_of_nonneg_left he (abs_nonneg ω))
  have hsq : Real.sin (ω * e) ^ 2 ≤ ω ^ 2 * (1 / 2 + ε) ^ 2 := by
    calc
      Real.sin (ω * e) ^ 2 = |Real.sin (ω * e)| ^ 2 := (sq_abs _).symm
      _ ≤ (|ω| * (1 / 2 + ε)) ^ 2 := by gcongr
      _ = ω ^ 2 * (1 / 2 + ε) ^ 2 := by rw [mul_pow, sq_abs]
  rw [hsinusoid, hphase, Real.cos_add_pi]
  have hcos := one_sub_cos_two_sin_sq (2 * (ω * e))
  rw [show 2 * (ω * e) / 2 = ω * e by ring] at hcos
  nlinarith only [hcos, mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * Δ by positivity),
    congrArg (fun x : ℝ => Δ * x) hcos]

/-- Starting at any natural iteration, test it and a second count obtained by rounding
a rational estimate of the half-period. The better marked readout is within
`2 * Δ * ω * (1 / 2 + ε)` of half the real-time peak, uniformly in the unknown phase. -/
theorem rounded_half_period_readout {M U : Type*} [Fintype M] [Fintype U]
    (β γ : ℝ) (η a : StateIndex M U → ℂ) (P Δ φ ω ε : ℝ) (q : ℚ) (n : ℕ)
    (hsinusoid : ∀ t : ℕ, markedReadout β γ η a t = P - Δ * Real.cos (2 * (ω * t + φ)))
    (hω : 0 < ω) (hΔ : 0 ≤ Δ) (hbound : Δ ≤ P) (hq : 0 ≤ q)
    (hestimate : |(q : ℝ) - Real.pi / (2 * ω)| ≤ ε) :
    (P + Δ) / 2 - 2 * Δ * ω * (1 / 2 + ε) ≤
      max (markedReadout β γ η a n) (markedReadout β γ η a (n + roundedReadout q)) := by
  let T := Real.pi / (2 * ω)
  have he := rounded_readout_error q T ε hq hestimate
  let x : ℝ := 2 * (ω * ((n : ℝ) + T) + φ)
  let y : ℝ := 2 * (ω * ((n : ℝ) + (roundedReadout q : ℝ)) + φ)
  have hxy : y - x = (2 * ω) * ((roundedReadout q : ℝ) - T) := by
    dsimp [x, y]
    ring
  have hcost := Real.abs_cos_sub_cos_le y x
  rw [hxy, abs_mul, abs_of_nonneg (show 0 ≤ 2 * ω by positivity)] at hcost
  have hcos := (le_abs_self (Real.cos y - Real.cos x)).trans
    (hcost.trans (mul_le_mul_of_nonneg_left he (by positivity)))
  have herr := mul_le_mul_of_nonneg_left hcos hΔ
  rcases two_measurement_half_max P Δ φ ω n (ne_of_gt hω) hΔ hbound with h | h
  · apply le_trans _ (le_max_left _ _)
    rw [hsinusoid]
    have : 0 ≤ 2 * Δ * ω * (1 / 2 + ε) :=
      mul_nonneg (by positivity) ((abs_nonneg _).trans he)
    linarith
  · apply le_trans _ (le_max_right _ _)
    rw [hsinusoid, Nat.cast_add]
    change (P + Δ) / 2 - 2 * Δ * ω * (1 / 2 + ε) ≤ P - Δ * Real.cos y
    change (P + Δ) / 2 ≤ P - Δ * Real.cos x at h
    linarith only [h, herr]

end Qatlib.Papers.RecurGrover00.MainResults
