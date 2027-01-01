/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Harmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# A decreasing cotangent remainder on the quarter circle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Real (sin cos log eulerMascheroniConstant)
open Set (Ioo Ioc)

variable {n k j : ℕ}


/-- The singular term is subtracted before sampling. Both inverses at
zero vanish under the real-field convention, giving the limiting value. -/
def remainder (x : ℝ) := cos x / sin x - x⁻¹

theorem endpoints : remainder 0 = 0 ∧ remainder (pi/2) = -2/pi := by
  simp [remainder]
  ring

theorem sin_positive {x : ℝ} (h : x ∈ Ioc 0 (pi/2)) : 0 < sin x :=
  Real.sin_pos_of_pos_of_lt_pi h.1 (h.2.trans_lt (by linarith [Real.pi_pos]))

theorem residual_le_zero {x : ℝ} (h : x ∈ Ioc 0 (pi/2)) : remainder x ≤ 0 := by
  rcases h.2.eq_or_lt with he|hu
  · rw [he, endpoints.2]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) Real.pi_pos.le
  have hx := h.1
  have hs := sin_positive h
  have hc := Real.cos_pos_of_mem_Ioo (show x ∈ Ioo (-(pi/2)) (pi/2) from
    ⟨by linarith [Real.pi_pos],hu⟩)
  have ht := Real.le_tan hx.le hu
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
  rw [remainder, sub_nonpos, ← one_div, div_le_div_iff₀ hs hx]
  linarith

theorem residual_derivative {x : ℝ} (h : x ∈ Ioc 0 (pi/2)) :
    HasDerivAt remainder (1/x^2 - 1/sin x^2) x := by
  have hs := sin_positive h
  have hx := h.1
  have hd := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs.ne').sub
    ((hasDerivAt_id' x).inv hx.ne')
  convert hd using 1
  · rfl
  rw [show -sin x * sin x - cos x * cos x = -1 by linarith only [Real.sin_sq_add_cos_sq x]]
  ring

theorem decreasing : AntitoneOn remainder (Set.Icc 0 (pi/2)) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  have hb' : b ∈ Ioc 0 (pi/2) := ⟨ha.1.trans_lt h, hb.2⟩
  rcases ha.1.eq_or_lt with hzero|hpos
  · rw [← hzero, endpoints.1]
    exact residual_le_zero hb'
  have hi : Set.Icc a b ⊆ Ioc 0 (pi/2) := fun _ hx => ⟨hpos.trans_le hx.1, hx.2.trans hb.2⟩
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope remainder
    (fun x => 1/x^2 - 1/sin x^2) h
    (fun x hx => (residual_derivative (hi hx)).continuousAt.continuousWithinAt)
    (fun x hx => residual_derivative (hi ⟨hx.1.le,hx.2.le⟩))
  have hc' := hi (show c ∈ Set.Icc a b from ⟨hc.1.le, hc.2.le⟩)
  have hs := sin_positive hc'
  have hn : 1/c^2 - 1/sin c^2 ≤ 0 := sub_nonpos.mpr
    (one_div_le_one_div_of_le (by positivity) Real.sin_sq_le_sq)
  rw [he, div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at hn
  exact hn

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
