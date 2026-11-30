/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.PeakBounds
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-!
# Rounding the first Grover peak

The readout time following Equation (17) of [BihamEtAl1999] is real.
Rounding it gives a natural number of applications of the source iterate.
The loss bound uses the actual rotation angle, so it applies also to a
single marked item or a flat success profile.
-/

namespace Qatlib.Papers.GroverArbAmp98.MainResults

open Qatlib.Papers.GroverArbAmp98.MainResults
open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics

/-- The nearest natural iteration count to the first real peak, with ties rounded up. -/
noncomputable def roundedPeakIterations {r m : ℕ} (x : Amps r m) : ℕ :=
  ⌊realPeakTime x 0 + 1 / 2⌋₊

/-- The source angle is strictly positive when there is a marked item. -/
private theorem angle_pos {r m : ℕ} (hr : 1 ≤ r) : 0 < omega r m := by
  have hsize : (0 : ℝ) < ((r + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + m)
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  unfold omega
  exact Real.arccos_pos.mpr (sub_lt_self _ (div_pos (by positivity) hsize))

/-- The rounded count is within half a step of the first real peak. -/
theorem rounded_peak_distance {r m : ℕ} (hr : 1 ≤ r) (x : Amps r m) :
    |(roundedPeakIterations x : ℝ) - realPeakTime x 0| ≤ 1 / 2 := by
  have htime : 0 ≤ realPeakTime x 0 := by
    unfold realPeakTime
    apply div_nonneg _ (angle_pos (m := m) hr).le
    push_cast
    linarith [Complex.arg_le_pi (hC x)]
  have hlo := Nat.lt_floor_add_one (realPeakTime x 0 + 1 / 2)
  have hhi := Nat.floor_le (a := realPeakTime x 0 + 1 / 2) (by positivity)
  unfold roundedPeakIterations
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A readout whose phase error is at most a half-step loses at most
`2r/(r+m)` times the oscillation amplitude from the continuous envelope. -/
theorem marked_probability_near_peak {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (x : Amps r m) (t : ℕ) (ht : |(t : ℝ) - realPeakTime x 0| ≤ 1 / 2) :
    Pmax x - (2 * (r : ℝ) / ((r + m : ℕ) : ℝ)) * DeltaP x ≤ probMarked (orbit x t) := by
  have hω := angle_pos (m := m) hr
  have hωπ : omega r m ≤ Real.pi := Real.arccos_le_pi _
  let error := 2 * omega r m * ((t : ℝ) - realPeakTime x 0)
  have habs : |error| ≤ omega r m := by
    dsimp [error]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * omega r m)]
    nlinarith [mul_le_mul_of_nonneg_left ht hω.le]
  have hcos : Real.cos (omega r m) ≤ Real.cos error := by
    rw [← Real.cos_abs (x := error)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hωπ habs
  have hphase : 2 * omega r m * (t : ℝ) + (hC x).arg = error + Real.pi := by
    dsimp [error, realPeakTime]
    push_cast
    field_simp [hω.ne']
    ring
  rw [TwoMeasurements.probMarked_eq_phase r m hr hm, hphase, Pmax_eq]
  change _ ≤ Pav x - DeltaP x * Real.cos (error + Real.pi)
  rw [Real.cos_add_pi]
  have hmul := mul_le_mul_of_nonneg_left hcos (DeltaP_nonneg x)
  rw [omega_cos r m (by omega)] at hmul
  linarith

/-- The same rounded source orbit satisfies the near-peak readout bound and
the square-root iteration bound with the half-step rounding overhead. -/
theorem rounded_peak_success_and_iterations {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    (x : Amps r m) :
    let t := roundedPeakIterations x
    Pmax x - (2 * (r : ℝ) / ((r + m : ℕ) : ℝ)) * DeltaP x ≤ probMarked (orbit x t) ∧
      (t : ℝ) ≤ Real.pi * Real.sqrt (((r + m : ℕ) : ℝ) / (r : ℝ)) / Real.sqrt 2 + 1 / 2 := by
  have hdist := rounded_peak_distance hr x
  refine ⟨marked_probability_near_peak hr (hr.trans hrm) x _ hdist, ?_⟩
  have htime := MeasurementTime.iterations_big_O r m ((hC x).arg / 2) hr (by omega)
  have htime' : realPeakTime x 0 ≤
      (Real.pi / 2 + |(hC x).arg / 2|) *
        Real.sqrt (((r + m : ℕ) : ℝ) / (r : ℝ)) / Real.sqrt 2 := by
    have hfirst : realPeakTime x 0 = (Real.pi / 2 - (hC x).arg / 2) / omega r m := by
      unfold realPeakTime
      push_cast
      ring
    rwa [hfirst, ← MeasurementTime.omegaR_eq_omega]
  have hcoef : Real.pi / 2 + |(hC x).arg / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Complex.abs_arg_le_pi (hC x)]
  have hbound : (Real.pi / 2 + |(hC x).arg / 2|) *
      Real.sqrt (((r + m : ℕ) : ℝ) / (r : ℝ)) / Real.sqrt 2 ≤
      Real.pi * Real.sqrt (((r + m : ℕ) : ℝ) / (r : ℝ)) / Real.sqrt 2 := by
    gcongr
  linarith [(abs_le.mp hdist).2]

/-- Round a supplied rational estimate using integer arithmetic. Negative counts are clamped
to zero. -/
def roundRationalIterations (estimate : ℚ) : ℕ :=
  (Rat.floor (estimate + 1 / 2)).toNat

/-- A nonnegative rational estimate within `η` of the real peak gives a count within
`1/2 + η` of that peak. -/
theorem rational_peak_distance {r m : ℕ} (x : Amps r m) (estimate : ℚ) (η : ℝ)
    (hnonneg : 0 ≤ estimate) (hestimate : |(estimate : ℝ) - realPeakTime x 0| ≤ η) :
    |(roundRationalIterations estimate : ℝ) - realPeakTime x 0| ≤ 1 / 2 + η := by
  let q : ℚ := estimate + 1 / 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hf : 0 ≤ ⌊q⌋ := Int.floor_nonneg.mpr hq
  have hcast : ((roundRationalIterations estimate : ℕ) : ℝ) = ((⌊q⌋ : ℤ) : ℝ) := by
    change (((⌊q⌋ : ℤ).toNat : ℕ) : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg hf
  have hlo : (q : ℝ) < ((⌊q⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hhi : ((⌊q⌋ : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.floor_le q
  rw [hcast]
  simp only [q, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hlo hhi
  obtain ⟨hl, hu⟩ := abs_le.mp hestimate
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Rounding a nonnegative rational estimate and executing that many source steps loses
at most half the squared phase-error bound times the oscillation amplitude. The stated bound
includes both the supplied estimation error and the half-step rounding error. -/
theorem rational_readout_success {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (x : Amps r m) (estimate : ℚ) (η : ℝ)
    (hnonneg : 0 ≤ estimate) (hestimate : |(estimate : ℝ) - realPeakTime x 0| ≤ η) :
    Pmax x - (2 * omega r m * (1 / 2 + η)) ^ 2 / 2 * DeltaP x ≤
      probMarked (orbit x (roundRationalIterations estimate)) := by
  have hω := angle_pos (m := m) hr
  let t := roundRationalIterations estimate
  let error := 2 * omega r m * ((t : ℝ) - realPeakTime x 0)
  have herr : |error| ≤ 2 * omega r m * (1 / 2 + η) := by
    dsimp only [error, t]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * omega r m)]
    exact mul_le_mul_of_nonneg_left (rational_peak_distance x estimate η hnonneg hestimate)
      (by positivity)
  have hsq := sq_le_sq.mpr (herr.trans (le_abs_self _))
  have hcos : 1 - (2 * omega r m * (1 / 2 + η)) ^ 2 / 2 ≤ Real.cos error := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := error)]
  have hphase : 2 * omega r m * (t : ℝ) + (hC x).arg = error + Real.pi := by
    dsimp [error, realPeakTime]
    push_cast
    field_simp [hω.ne']
    ring
  change _ ≤ probMarked (orbit x t)
  rw [TwoMeasurements.probMarked_eq_phase r m hr hm, hphase, Pmax_eq]
  change _ ≤ Pav x - DeltaP x * Real.cos (error + Real.pi)
  rw [Real.cos_add_pi]
  linarith [mul_le_mul_of_nonneg_left hcos (DeltaP_nonneg x)]

end Qatlib.Papers.GroverArbAmp98.MainResults
