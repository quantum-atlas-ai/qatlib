/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Slope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Directional limits at any interior Hamming fraction

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing

variable {I : ℕ → ℕ}

/-- The rightward exponent converges along every sequence of layers
with the given limiting fraction. -/
theorem rise_limit (ha : 0 < a)
    (hx : Tendsto (fun n => fraction n (I n)) atTop (𝓝 x)) :
    Tendsto (fun n => rise a n (I n)) atTop (𝓝 (gradient x/a)) := by
  have hp : Continuous gradient := by unfold gradient;fun_prop
  have hh := (hp.tendsto x).comp hx
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hw := (((hx.const_mul 52).sub_const 36).div_atTop ht)
  have hs : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop := by
    simpa only [sq] using ht.atTop_mul_atTop₀ ht
  have hu := (tendsto_const_nhds (x := (24:ℝ))).div_atTop hs
  have he := ((hh.add hw).add hu).div_const a
  rw [add_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (rise_eq ha hn (I n)).symm

/-- A positive limiting fraction makes the preceding edge available. -/
theorem eventually_present (hx : 0 < x)
    (h : Tendsto (fun n => fraction n (I n)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, 0 < I n := by
  filter_upwards [h.eventually (lt_mem_nhds hx)] with n hn
  change 0 < fraction n (I n) at hn
  by_contra! he
  simp [fraction,Nat.eq_zero_of_le_zero he] at hn

/-- The reverse edge has the same exponent limit, despite its
different finite-size shift. -/
theorem fall_limit (ha : 0 < a) (hx : 0 < x)
    (h : Tendsto (fun n => fraction n (I n)) atTop (𝓝 x)) :
    Tendsto (fun n => rise a n (I n-1)) atTop (𝓝 (gradient x/a)) := by
  have hp : Continuous gradient := by unfold gradient;fun_prop
  have hh := (hp.tendsto x).comp h
  have hw := ((h.const_sub 1).const_mul 4).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (hh.add hw).div_const a
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0,eventually_present hx h] with n hn hi
  exact (fall_eq ha hn hi).symm

/-- The derivative criterion in the large-size interior limit, for the
actual bit proposal at the temperature in Fig. 4. -/
theorem right_eventually (ha : 0 < a) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (h : Tendsto (fun n => fraction n (I n)) atTop (𝓝 x)) (hs : slope a x < 0) :
    ∀ᶠ n in atTop, ∀ z : Bits n, hammingWeight z = I n →
      move ha z (I n-1) < move ha z (I n+1) := by
  have hr : Tendsto (fun n => rightProb a n (I n)) atTop
      (𝓝 ((1-x)*min 1 (exp (-(gradient x/a))))) :=
    (h.const_sub 1).mul (tendsto_const_nhds.min (rise_limit ha h).neg.rexp)
  have hl : Tendsto (fun n => leftProb a n (I n)) atTop
      (𝓝 (x*min 1 (exp (gradient x/a)))) :=
    h.mul (tendsto_const_nhds.min (fall_limit ha hx.1 h).rexp)
  filter_upwards [eventually_gt_atTop 0,eventually_present hx.1 h,
    hl.eventually_lt hr ((compare_limit ha hx).mpr hs)] with n hn hi hv
  intro z hz
  rw [move_up ha z hz hn,move_down ha z hz hi]
  exact hv

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
