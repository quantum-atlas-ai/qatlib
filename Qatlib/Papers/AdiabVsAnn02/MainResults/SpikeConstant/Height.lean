/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Absolute
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.LocalMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Limit of the scaled first absolute moment

The displacement estimate converts directly to an error in the
normalized height of the trial. The mass asymptotic and the vanishing
detuning give the limit at the actual minimizing parameters.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Filter Real Set
open scoped Topology

/-- The absolute height divided by the square root of the block count. -/
def height (m : ℕ) (p : ℝ) := average (4*m) p (tent m) / √(m:ℝ)

private theorem shift_eq (m : ℕ) (p : ℝ) :
    √(m:ℝ) * √(detune m p) = |shift m p| := by
  have hh : 0 ≤ detune m p := by unfold detune;positivity
  apply (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt hh,sq_abs,shift,detune]
  ring

/-- The rescaled mean differs from its central contribution by at
most the square root of the detuning. -/
theorem height_error {m : ℕ} {p : ℝ} (hm : 0 < m) (hp : p ∈ Ioo (0:ℝ) 1) :
    |height m p - (1+2*p)*(√(m:ℝ)*atom m p)| ≤ √(detune m p) := by
  have hs : 0 < √(m:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hs
  rw [shift_eq,← abs_of_pos hs,← abs_mul,abs_of_pos hs]
  have he : √(m:ℝ) * (height m p - (1+2*p)*(√(m:ℝ)*atom m p)) =
      average (4*m) p (tent m) - bend m p * atom m p := by
    rw [height,mul_sub,mul_div_cancel₀ _ hs.ne',bend]
    have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
    linarith only [congrArg (fun x => x*((1+2*p)*atom m p)) hh]
  rw [he]
  exact deviation hm hp

/-- Limit of the rescaled mean along arbitrary minimizing sequences. -/
theorem Minimizes.height_limit {d : ℝ} {u : ℕ → ℝ} (h : Minimizes d u) (hd : 0 < d) :
    Tendsto (fun m => height m (bias d (u m))) atTop (𝓝 ((3/2)*central)) := by
  have ht := (((h.bias_limit hd).const_mul 2).const_add 1).mul (h.mass_limit hd)
  rw [show (1:ℝ)+2*(1/4) = 3/2 by norm_num] at ht
  have he := (h.centered hd).sqrt
  rw [Real.sqrt_zero] at he
  have hl := ht.sub he
  have hu := ht.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h.inside hd,eventually_gt_atTop (0:ℕ)] with m hs hm
    have hh := (abs_le.mp (height_error hm (interior hd hs))).1
    exact sub_le_iff_le_add.mpr (by linarith only [hh])
  · filter_upwards [h.inside hd,eventually_gt_atTop (0:ℕ)] with m hs hm
    have hh := (abs_le.mp (height_error hm (interior hd hs))).2
    linarith only [hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
