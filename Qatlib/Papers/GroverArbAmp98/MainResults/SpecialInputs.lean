/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.MeanCurve

@[expose] public section

/-!
# Best and worst input states for the search envelope

The loss from one in the real-time envelope is a sum of two squares:
the unmarked deviation mass and a weighted imbalance of the rotating
components. We also characterize zero success directly in the original
amplitudes. See arXiv:quant-ph/9807027v2, pp. 3–4.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.SpecialInputs

open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.MeanCurve
open Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair

variable {r m : ℕ}

/-- Twice the oscillation baseline, expressed in the initial means and
the marked deviation. No normalization hypothesis is needed. -/
theorem baseline (hm : 1 ≤ m) (x : Amps r m) :
    2 * Pav x = 2 * varMarked x + (m : ℝ) * Complex.normSq (lbar x 0) +
      (r : ℝ) * Complex.normSq (kbar x 0) := by
  have hs : Complex.normSq (sC r m) = (r : ℝ) / m := by
    rw [sC, sReal, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by positivity)]
  rw [Pav, fplus, fminus, Complex.normSq_add, Complex.normSq_sub]
  simp only [lbar_zero, kbar_zero, Complex.normSq_mul, Complex.normSq_I, hs]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The exact deficit of the real peak from unit success. -/
theorem peak_deficit (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m)
    (hn : probMarked x + probUnmarked x = 1) :
    1 - Pmax x = (∑ j, Complex.normSq (x.2 j - lbar x 0)) +
      (m : ℝ) / 4 * (‖fplus x‖ - ‖fminus x‖) ^ 2 := by
  have hv := baseline hm x
  have hb := (normalized_baseline_and_peak hr hm x hn).1
  have hp : Pav x = varMarked x +
      (m : ℝ) / 4 * (‖fplus x‖ ^ 2 + ‖fminus x‖ ^ 2) := by
    rw [Pav, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [Pmax_eq, DeltaP, hC, norm_mul, norm_mul, norm_star, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2)]
  linarith only [hv,hb,hp]

/-- Equal rotating radii give exactly the formula on p. 4, including
the case where both radii vanish. -/
theorem equal_radii (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m)
    (hn : probMarked x + probUnmarked x = 1) (he : ‖fplus x‖ = ‖fminus x‖) :
    Pmax x = 1 - ∑ j, Complex.normSq (x.2 j - lbar x 0) := by
  have h := peak_deficit hr hm x hn
  rw [he, sub_self, zero_pow (by decide), mul_zero, add_zero] at h
  linarith

/-- The envelope reaches one precisely for constant unmarked amplitudes
and equal rotating radii. Reaching one at an integer time is stronger. -/
theorem peak_one_iff (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m)
    (hn : probMarked x + probUnmarked x = 1) :
    Pmax x = 1 ↔ (∀ j, x.2 j = lbar x 0) ∧ ‖fplus x‖ = ‖fminus x‖ := by
  have h := peak_deficit hr hm x hn
  constructor
  · intro hx
    have hu : 0 ≤ ∑ j, Complex.normSq (x.2 j - lbar x 0) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hp : 0 ≤ (m : ℝ) / 4 * (‖fplus x‖ - ‖fminus x‖) ^ 2 := by positivity
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (x.2 j - lbar x 0))).mp
        (by linarith only [h,hx,hp,hu])
    refine ⟨fun j => sub_eq_zero.mp (Complex.normSq_eq_zero.mp
      (h0 j (Finset.mem_univ _))), ?_⟩
    by_contra hne
    have hx' : 0 < (m : ℝ) / 4 * (‖fplus x‖ - ‖fminus x‖) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · rintro ⟨hu,he⟩
    rw [equal_radii hr hm x hn he]
    simp [hu]

/-- No marked component and zero unmarked mean are jointly necessary
and sufficient for an identically zero success envelope. -/
theorem peak_zero_iff (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m) :
    Pmax x = 0 ↔ (∀ i, x.1 i = 0) ∧ lbar x 0 = 0 := by
  have hv : 2 * Pav x = probMarked x + varMarked x +
      m * Complex.normSq (lbar x 0) := by
    have h := baseline hm x
    have he : probMarked x = varMarked x + (r : ℝ) * Complex.normSq (kbar x 0) := by
      simpa only [probMarked, varMarked, kbar_zero] using sum_normSq_centered hr x.1
    linarith only [h,he]
  constructor
  · intro hx
    have h₁ : 0 ≤ probMarked x := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h₂ : 0 ≤ varMarked x := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h₃ : 0 ≤ (m : ℝ) * Complex.normSq (lbar x 0) :=
      mul_nonneg (by positivity) (Complex.normSq_nonneg _)
    rw [Pmax_eq] at hx
    have hd := DeltaP_nonneg x
    have he : probMarked x = 0 := by linarith
    have hu : (m : ℝ) * Complex.normSq (lbar x 0) = 0 := by linarith
    refine ⟨fun i => Complex.normSq_eq_zero.mp ?_, Complex.normSq_eq_zero.mp ?_⟩
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
        he i (Finset.mem_univ _)
    · exact (mul_eq_zero.mp hu).resolve_left (by positivity)
  · rintro ⟨hk,hl⟩
    have hq : kbar x 0 = 0 := by simp [kbar_zero, ampAvg, hk]
    have hb : Pav x = 0 := by
      have h0 : varMarked x = 0 := by simp [varMarked, hk, hq]
      have hp : probMarked x = 0 := by simp [probMarked, hk]
      rw [h0, hp, hl, map_zero, mul_zero] at hv
      linarith
    rw [Pmax_eq]
    linarith [DeltaP_nonneg x, DeltaP_le_Pav x]

/-- The normalized worst case in terms of actual readouts, means,
rotating components and deviation masses. -/
theorem worst_case (hr : 1 ≤ r) (hm : 1 ≤ m) (x : Amps r m)
    (hn : probMarked x + probUnmarked x = 1) (hz : Pmax x = 0) :
    varMarked x = 0 ∧ kbar x 0 = 0 ∧ lbar x 0 = 0 ∧ fplus x = 0 ∧ fminus x = 0 ∧
      (∑ j, Complex.normSq (x.2 j - lbar x 0)) = 1 ∧ ∀ t, read x t = 0 := by
  obtain ⟨hk,hl⟩ := (peak_zero_iff hr hm x).mp hz
  have hq : kbar x 0 = 0 := by simp [kbar_zero, ampAvg, hk]
  have hp : fplus x = 0 := by rw [fplus, ← lbar_zero, ← kbar_zero, hq, hl]; ring
  have he : fminus x = 0 := by rw [fminus, ← lbar_zero, ← kbar_zero, hq, hl]; ring
  refine ⟨by simp [varMarked, hk, hq], hq, hl, hp, he, ?_, fun t => ?_⟩
  · simpa [hl, probMarked, probUnmarked, hk] using hn
  · have hc := constant_case hr hm (Or.inl hp) t
    rw [hc.2.1, hc.2.2, hz]

end Qatlib.Papers.GroverArbAmp98.MainResults.SpecialInputs
