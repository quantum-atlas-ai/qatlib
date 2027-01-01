/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.RoundedPeakReadout
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Integer times for a uniform eight-address input

After Equation (17), [BihamEtAl1999] give a peak time and a spacing
between two readouts. For one marked address out of eight the continuous
envelope is one. A parity argument excludes equality at every natural
iteration count and also excludes the prescribed half-period spacing.
The readout uses the query and diffusion circuit of the paper.

[Fixed source, pp. 4–5](https://arxiv.org/pdf/quant-ph/9807027v2#page=4).
-/

set_option autoImplicit false

noncomputable section
namespace Qatlib.Papers.GroverArbAmp98.MainResults.IntegerObstruction

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics

private theorem cosine : Real.cos (omega 1 7) = 3 / 4 := by
  rw [omega_cos 1 7 (by decide)]
  norm_num

private theorem positive : 0 < omega 1 7 := by
  unfold omega
  exact Real.arccos_pos.mpr (by norm_num)

private def scaled (k : ℕ) : ℝ := 2 ^ k * (2 * Real.cos (k * omega 1 7))

private theorem recurrence (k : ℕ) : scaled (k + 2) = 3 * scaled (k + 1) - 4 * scaled k := by
  let w := omega 1 7
  have h : Real.cos (((k : ℝ) + 2) * w) = 3 / 2 * Real.cos (((k : ℝ) + 1) * w) -
      Real.cos (k * w) := by
    have h₁ := Real.cos_add (((k : ℝ) + 1) * w) w
    have h₂ := Real.cos_sub (((k : ℝ) + 1) * w) w
    have hc : Real.cos w = 3 / 4 := cosine
    rw [show ((k : ℝ) + 1) * w + w = (k + 2) * w by ring, hc] at h₁
    rw [show ((k : ℝ) + 1) * w - w = k * w by ring, hc] at h₂
    linarith only [h₁, h₂]
  unfold scaled
  rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, h, pow_add, pow_succ]
  ring

private theorem parity (k : ℕ) :
    ∃ a b : ℤ, scaled k = a ∧ scaled (k + 1) = 2 * (b : ℝ) + 1 := by
  induction k with
  | zero => exact ⟨2, 1, by norm_num [scaled], by norm_num [scaled, cosine]⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    refine ⟨2 * b + 1, 3 * b - 2 * a + 1, ?_, ?_⟩
    · push_cast
      exact hb
    · rw [recurrence k, hb, ha]
      push_cast
      ring

/-- No positive integral multiple of the rotation angle has an integer cosine. -/
theorem cosine_nonintegral {k : ℕ} (hk : 0 < k) (z : ℤ) :
    Real.cos (k * omega 1 7) ≠ z := by
  intro h
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k =>
    obtain ⟨_, b, _, hb⟩ := parity k
    unfold scaled at hb
    rw [h] at hb
    have he : 2 * ((2 : ℤ) ^ (k + 1) * z) = 2 * b + 1 := by
      have h' : 2 * ((2 : ℝ) ^ (k + 1) * z) = 2 * (b : ℝ) + 1 := by
        rw [← hb]
        ring
      exact_mod_cast h'
    omega

/-- No two natural readout times realize the half period required after Eq. (17). -/
theorem no_integer_spacing (t u : ℕ) :
    (u : ℝ) ≠ (t : ℝ) + Real.pi / (2 * omega 1 7) := by
  intro hu
  have hp : (0 : ℝ) < 2 * omega 1 7 := mul_pos (by norm_num) positive
  have htu : t < u := by
    have h' : (t : ℝ) < u := by rw [hu]; exact lt_add_of_pos_right _ (div_pos Real.pi_pos hp)
    exact_mod_cast h'
  have he : ((u - t : ℕ) : ℝ) * omega 1 7 = Real.pi / 2 := by
    rw [Nat.cast_sub htu.le]
    have hs : (u : ℝ) - t = Real.pi / (2 * omega 1 7) := by linarith only [hu]
    have hd := (eq_div_iff hp.ne').mp hs
    linarith only [hd]
  apply cosine_nonintegral (Nat.sub_pos_of_lt htu) 0
  rw [he, Real.cos_pi_div_two, Int.cast_zero]

/-- Equal positive amplitudes on the one marked and seven unmarked addresses. -/
def input : Amps 1 7 :=
  (fun _ => Real.sqrt (1 / 8), fun _ => Real.sqrt (1 / 8))

private theorem weight : Complex.normSq (Real.sqrt (1 / 8) : ℂ) = 1 / 8 := by
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by norm_num)]

/-- The two classes have total Born mass one. -/
theorem input_mass : probMarked input + probUnmarked input = 1 := by
  norm_num [input, probMarked, probUnmarked, weight, Finset.sum_const]

private theorem mean_one : ampAvg input.1 = (Real.sqrt (1 / 8) : ℂ) := by
  norm_num [ampAvg, input, Finset.sum_const]

private theorem mean_seven : ampAvg input.2 = (Real.sqrt (1 / 8) : ℂ) := by
  norm_num [ampAvg, input, Finset.sum_const]
  ring

private theorem cross : hC input = wC 1 7 / 2 := by
  have hc : star (fminus input) = fplus input := by
    rw [fminus, fplus, mean_one, mean_seven, star_eq_starRingEnd]
    simp [sC]
  have hs : sC 1 7 ^ 2 = 1 / 7 := by norm_num [sC_sq 1 7 (by decide)]
  have hu : (Real.sqrt (1 / 8) : ℂ) ^ 2 = 1 / 8 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hfactor : fplus input = (1 + Complex.I * sC 1 7) * (Real.sqrt (1 / 8) : ℂ) := by
    rw [fplus, mean_one, mean_seven]
    ring
  rw [hC, hc, ← pow_two, hfactor, mul_pow, hu, add_sq, mul_pow, Complex.I_sq, hs]
  norm_num [wC]
  ring

private theorem baseline : Pav input = 1 / 2 := by
  have h := (normalized_baseline_and_peak (by decide) (by decide) input input_mass).1
  rw [h, lbar_zero, kbar_zero, mean_one, mean_seven, weight]
  norm_num [input]

/-- The continuous upper envelope of the normalized uniform example is one. -/
theorem envelope : Pmax input = 1 := by
  rw [Pmax_eq, baseline, DeltaP, cross, norm_div, norm_wC 1 7 (by decide)]
  norm_num

/-- Exact success profile of the discrete orbit of the eight equal amplitudes. -/
theorem orbit_profile (t : ℕ) :
    probMarked (orbit input t) =
      1 / 2 - Real.cos (((2 * t + 1 : ℕ) : ℝ) * omega 1 7) / 2 := by
  have h : rot 1 7 (2 * t) * hC input =
      ((1 / 2 : ℝ) : ℂ) *
        Complex.exp (((((2 * t + 1 : ℕ) : ℝ) * omega 1 7 : ℝ) : ℂ) * Complex.I) := by
    rw [cross, rot, wC_eq_exp 1 7 (by decide), ← mul_div_assoc,
      ← Complex.exp_add]
    push_cast
    rw [show (2 * (t : ℂ)) * (omega 1 7 : ℂ) * Complex.I + omega 1 7 * Complex.I =
      (2 * t + 1) * (omega 1 7 : ℂ) * Complex.I by ring]
    ring
  rw [probMarked_orbit_eq (by decide) (by decide), baseline, h, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- Every integer iteration has marked mass strictly below the real envelope. -/
theorem strict_orbit (t : ℕ) : probMarked (orbit input t) < Pmax input := by
  let x := ((2 * t + 1 : ℕ) : ℝ) * omega 1 7
  have hne : Real.cos x ≠ -1 := by
    simpa only [Int.cast_neg, Int.cast_one] using
      cosine_nonintegral (k := 2 * t + 1) (by omega) (-1)
  have hlt : -1 < Real.cos x := (Real.neg_one_le_cos x).lt_of_ne (Ne.symm hne)
  rw [orbit_profile, envelope]
  unfold x at hlt
  linarith only [hlt]

/-- In particular, none of the printed real peak times is a natural readout time. -/
theorem no_integer_peak (j t : ℕ) : (t : ℝ) ≠ realPeakTime input j := by
  intro h
  exact (strict_orbit t).ne
    (marked_probability_at_integral_peak (by decide) (by decide) input j t positive.ne' h)

/-- A single normalized input witnesses both integer obstructions in the source.
The real profile reaches one at every proposed peak. The actual circuit never
does, and no two iteration counts have the proposed half-period spacing. -/
theorem counterexample :
    Normalized (joinSearchAmps input) ∧ Pmax input = 1 ∧
      (∀ j : ℕ, MeasurementTime.successAt (Pav input) (DeltaP input)
        (2 * (omega 1 7 * realPeakTime input j + (hC input).arg / 2)) = 1) ∧
      (∀ t : ℕ, MeasureProb (Run (arbitraryPhaseOracle 1 7)
        (RepeatCircuit (arbitraryIteration 1 7) t) (joinSearchAmps input))
        (arbitraryMarkedEvent 1 7) < 1) ∧
      ∀ t u : ℕ, (u : ℝ) ≠ (t : ℝ) + Real.pi / (2 * omega 1 7) := by
  refine ⟨?_, envelope, fun j => (real_peak_time_value input j positive.ne').trans envelope,
    fun t => ?_, no_integer_spacing⟩
  · simpa only [Normalized, Fintype.sum_sum_type, joinSearchAmps, Sum.elim_inl, Sum.elim_inr,
      probMarked, probUnmarked, Complex.normSq_eq_norm_sq] using input_mass
  · rw [run_arbitrary_iterations (by decide) (by decide), joined_marked_probability]
    exact (strict_orbit t).trans_eq envelope

end Qatlib.Papers.GroverArbAmp98.MainResults.IntegerObstruction
