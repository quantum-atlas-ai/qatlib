/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Height
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.ShiftedTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized trial ratio at arbitrary minimizing parameters

The filled tent has squared norm asymptotic to three quarters of m.
The remaining gain is twice the scaled mean height minus the cost of
the single exceptional layer in physical energy units.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Real Set Filter
open scoped Topology

/-- Squared trial norm per block of four bits. -/
def denominator (m : ℕ) (p : ℝ) := size m p / m

/-- Lower gain divided by √m. -/
def numerator (m : ℕ) (d s : ℝ) :=
  scale d s * (2 * height m (bias d s)) -
    3*s*(√(m:ℝ)*atom m (bias d s))

private theorem normalized {m : ℕ} (hm : 0 < m) (p : ℝ) :
    denominator m p = 4*p*(1-p) + detune m p +
      (2*height m p + 1/√(m:ℝ)) / √(m:ℝ) := by
  have he : (2*height m p + 1/√(m:ℝ)) / √(m:ℝ) =
      (2*average (4*m) p (tent m)+1)/m := by
    rw [height,← mul_div_assoc,← add_div,div_div,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [he,denominator,size,variance,shift,detune]
  push_cast
  field_simp
  ring

/-- Finite comparison in the units used in the limit. -/
theorem trial_comparison {m : ℕ} (hm : 0 < m) {d s : ℝ} (hd : 0 < d)
    (hs : s ∈ Ico (0:ℝ) 1) :
    numerator m d s ≤ √(m:ℝ) * spikeFieldGap (4*m) d s * denominator m (bias d s) := by
  let p := bias d s
  have hr : 0 < √(m:ℝ) := by positivity
  have hq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have he : √(m:ℝ) * numerator m d s =
      scale d s * (2 * average (4*m) p (tent m)) - 3*s*m*atom m p := by
    change √(m:ℝ) * (scale d s * (2 * height m p) - 3*s*(√(m:ℝ)*atom m p)) = _
    rw [height,mul_sub,mul_left_comm _ (scale d s),mul_left_comm _ 2,
      mul_div_cancel₀ _ hr.ne']
    linarith only [congrArg (fun a => 3*s*a*atom m p) hq]
  apply le_of_mul_le_mul_left _ hr
  rw [he]
  apply (improved_trial hm hd hs).trans_eq
  rw [denominator,← mul_assoc,← mul_assoc,← sq,hq]
  rw [mul_right_comm,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  exact mul_comm _ _

namespace Minimizes

variable {d : ℝ} {u : ℕ → ℝ} (h : Minimizes d u)
include h

/-- The normalized trial norm tends to its positive limit. -/
theorem denominator_limit (hd : 0 < d) :
    Tendsto (fun m => denominator m (bias d (u m))) atTop (𝓝 (3/4)) := by
  have hp := h.bias_limit hd
  have hw := ((h.height_limit hd).const_mul 2).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop grows)
  have ht := ((((hp.const_mul 4).mul (hp.const_sub 1)).add (h.centered hd))).add
    (hw.div_atTop grows)
  rw [show 4*(1/4:ℝ)*(1-1/4)+0+0 = 3/4 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (normalized hm _).symm

/-- Exact scale of the gain from the filled trial. -/
theorem numerator_limit (hd : 0 < d) :
    Tendsto (fun m => numerator m d (u m)) atTop (𝓝 (3*resonance d*central)) := by
  have ht := ((h.scale_limit hd).mul ((h.height_limit hd).const_mul 2)).sub
    (((h.location hd).const_mul 3).mul (h.mass_limit hd))
  rw [show 2*resonance d*(2*(3/2*central))-3*resonance d*central =
      3*resonance d*central by ring] at ht
  exact ht

end Minimizes

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
