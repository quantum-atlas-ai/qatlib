/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Window

@[expose] public section

/-!
# Removing the auxiliary sorting depth from the high-precision cost
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (width width_bound denseCost binary_size space_eq)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (ports)

variable {m q b h k u a n : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
  (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (allowance slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)

variable {s t τ ε : ℝ}

/-- Natural logarithm of the regularized time-precision ratio. -/
def length (τ ε : ℝ) := Real.log (scale τ / accuracy ε)

theorem length_lower (τ : ℝ) (he : 0 < ε) : 4/3 ≤ length τ ε := by
  have hh : 4 ≤ scale τ / accuracy ε := by
    rw [le_div_iff₀ (precision_pos he),accuracy]
    linarith only [min_le_right ε (2:ℝ),time_ge τ]
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 4) hh
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at hl
  exact (show 4/3 ≤ 2*Real.log 2 by linarith only [Real.log_two_gt_d9]).trans hl

theorem length_gt (τ : ℝ) (he : 0 < ε) : 1 < length τ ε :=
  (by norm_num : (1:ℝ) < 4/3).trans_le (length_lower τ he)

theorem denominator (τ : ℝ) (he : 0 < ε) : 1/4 ≤ Real.log (length τ ε) := by
  have hp := zero_lt_one.trans (length_gt τ he)
  have hi : (length τ ε)⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [length_lower τ he]
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hx
  linarith only [hi,hx]

theorem mesh (τ : ℝ) (he : 0 < ε) :
    (depth (budget τ ε) : ℝ) ≤ 11 * length τ ε ∧
    (slots (budget τ ε) : ℝ) ≤ 451*(length τ ε / Real.log (length τ ε)) := by
  obtain ⟨hp,hq⟩ := bounded τ he
  have hu : accuracy ε / scale τ ≤ 1 := hq.trans (by norm_num)
  have hr : 1 * (1:ℝ) / (accuracy ε / scale τ) = scale τ / accuracy ε := by
    rw [one_mul,one_div,inv_div]
  have hx : 1 < Real.log (1 * (1:ℝ) / (accuracy ε / scale τ)) := by
    rw [hr]
    exact length_gt τ he
  have hb := Refinement.depth_bound (s:=1) (t:=1) (by norm_num) hp hu hx
  have hh := Addressed.slot_bound (s:=1) (t:=1) (by norm_num) hp hu hx
  simp only [hr] at hb hh
  exact ⟨hb,hh⟩

theorem slot_linear (τ : ℝ) (he : 0 < ε) :
    (slots (budget τ ε):ℝ) ≤ 1804*length τ ε := by
  have hd := denominator τ he
  have hp := zero_lt_one.trans (length_gt τ he)
  refine (mesh τ he).2.trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (Real.log_pos (length_gt τ he))]
  linarith only [mul_le_mul_of_nonneg_left hd hp.le]

/-- While the exponential exact-synthesis fallback is too costly, the
sorting depth is bounded by a linear function of the system width. -/
theorem levels (he : 0 < ε) (hl : length τ ε ≤ (4:ℝ)^(n+n+n)) :
    level (slots (budget τ ε)) ≤ 12+(n+n+n)*2 := by
  apply Nat.clog_le_of_le_pow
  have h : 1 ≤ length τ ε := (length_gt τ he).le
  have hh : (slots (budget τ ε):ℝ)+slots (budget τ ε)+1 ≤
      (2:ℝ)^(12+(n+n+n)*2) := by
    rw [pow_add,mul_comm (n+n+n) 2,pow_mul,show (2:ℝ)^2=4 by norm_num]
    linarith only [slot_linear τ he,h,hl]
  exact_mod_cast hh

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
