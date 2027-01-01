/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two central labels for a singleton in a register of size 1024
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Precision

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Papers.AmpEstBrass00.OffGridQPE
variable {M : ℕ}


/-- The success angle when one of 1024 positions is marked. -/
def theta := Real.arcsin (1/32)

/-- The displacement in turns from the positive peak to its nearest label. -/
def offset := theta/pi - 14/1408

theorem theta_spec : 0 < theta ∧ theta < pi/2 ∧ sin theta = 1/32 := by
  unfold theta
  exact ⟨Real.arcsin_pos.mpr (by norm_num),Real.arcsin_lt_pi_div_two.mpr (by norm_num),
    Real.sin_arcsin (by norm_num) (by norm_num)⟩

theorem theta_range : 1/32 ≤ theta ∧ theta ≤ 0.03126 := by
  obtain ⟨ht,hp,hs⟩ := theta_spec
  constructor
  · rw [← hs]; exact Real.sin_le ht.le
  · have hh : 1/32 ≤ sin 0.03126 := by
      linarith only [Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.03126)]
    by_contra! hx
    have hm := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(pi/2) ≤ 0.03126) hp.le hx
    exact (hs.trans_le hh).not_gt hm

theorem offset_bound :
    0 < offset ∧ offset < 1/2 ∧ 1408*offset*pi ≤ 1/20 := by
  obtain ⟨hl,hu⟩ := theta_range
  have he : offset*pi = theta - (14/1408)*pi := by
    unfold offset
    rw [sub_mul,div_mul_cancel₀ _ Real.pi_pos.ne']
  refine ⟨?_,?_,?_⟩
  · apply (mul_lt_mul_iff_left₀ Real.pi_pos).mp
    rw [he,zero_mul]
    linarith only [hl,Real.pi_lt_d6]
  · apply (mul_lt_mul_iff_left₀ Real.pi_pos).mp
    rw [he]
    linarith only [hu,Real.pi_gt_d6]
  · rw [mul_assoc,he]
    linarith only [hu,Real.pi_gt_d6]

def pos : Fin 1408 := ⟨14,by decide⟩
def neg : Fin 1408 := ⟨1394,by decide⟩

theorem positive_peak :
    99/100 ≤ ‖qpeKernel 1408 (theta/pi) pos‖^2 := by
  obtain ⟨hp,hu,hm⟩ := offset_bound
  apply central_label (by decide) _ _ _ hp
  · simpa only [Nat.cast_ofNat] using hm
  · apply dist_formula _ _ 0 _ _ hu
    simp only [pos,Nat.cast_ofNat,Int.cast_zero,sub_zero]
    exact abs_of_pos hp

theorem negative_peak :
    99/100 ≤ ‖qpeKernel 1408 (-theta/pi) neg‖^2 := by
  obtain ⟨hp,hu,hm⟩ := offset_bound
  apply central_label (by decide) _ _ _ hp
  · simpa only [Nat.cast_ofNat] using hm
  · apply dist_formula _ _ (-1) _ _ hu
    simp only [neg,Nat.cast_ofNat,Int.cast_neg,Int.cast_one]
    rw [show -theta / pi - 1394/1408 - (-1) = -offset by unfold offset; ring,
      abs_neg,abs_of_pos hp]

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
