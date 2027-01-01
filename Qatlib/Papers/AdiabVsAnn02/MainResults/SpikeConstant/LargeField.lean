/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant.Field
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeFieldLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The different coefficient at growing driver strength

This separates the earlier library convention from the unit field in
the reported position. Uniform comparison over the minimizing paths
allows arbitrary rates of growth of the positive field.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Filter QuantumSpike Real Tunneling Set
open scoped Topology

private theorem high : Tendsto coefficient atTop (𝓝 (8*central)) := by
  have ht : Tendsto (fun d : ℝ => d+√3) atTop atTop :=
    tendsto_atTop_mono (fun d : ℝ => le_add_of_nonneg_right (sqrt_nonneg (3:ℝ))) tendsto_id
  have hr := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := √3)).div_atTop ht)
  have hh := (hr.const_mul 8).mul_const central
  rw [sub_zero,mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [coefficient,resonance]
  have eq : 1-√3/(d+√3) = d/(d+√3) := by field_simp;ring
  rw [eq]

/-- The minimum prefactor is different when the initial field grows
without bound, however slowly or rapidly. -/
theorem large_field (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) :
    Tendsto (fun m : ℕ => √((4*m:ℕ):ℝ) * minimumGap (4*m) (D m)) atTop
      (𝓝 (8*central)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨d,hd,hl⟩ :=
      ((eventually_gt_atTop (0:ℝ)).and (high.eventually (Ioi_mem_nhds ha))).exists
    filter_upwards [hD.eventually (eventually_ge_atTop d),
      (minimum_limit hd).eventually (Ioi_mem_nhds hl)] with m hm hu
    exact lt_of_lt_of_le hu (mul_le_mul_of_nonneg_left (field_mono _ hd hm) (sqrt_nonneg _))
  · intro b hb
    obtain ⟨u,hu,ht⟩ := unit_minimizers
    have hr : 0 < 1/(1+√3) := by positivity
    have hv := (minimum_limit zero_lt_one).div ht hr.ne'
    rw [coefficient,resonance,show 8*(1/(1+√3))*central/(1/(1+√3)) = 8*central by
      field_simp] at hv
    filter_upwards [hD.eventually (eventually_gt_atTop (0:ℝ)),
      ht.eventually (Ioi_mem_nhds hr),hv.eventually (Iio_mem_nhds hb)] with m hd hm hh
    have hl := field_upper (4*m) hd (t := u m) ⟨hm,(hu m).1.2⟩
    rw [(hu m).2] at hl
    have hw := mul_le_mul_of_nonneg_left hl (sqrt_nonneg (((4*m:ℕ):ℝ)))
    rw [← mul_div_assoc] at hw
    exact lt_of_le_of_lt hw hh

/-- Exact asymptotic prefactor under the earlier field (n−1)/2. -/
theorem legacy_limit :
    Tendsto (fun m : ℕ => √((4*m:ℕ):ℝ) * spikeGap (4*m)) atTop
      (𝓝 (8*central)) := by
  apply large_field (fun m => (((4*m:ℕ):ℝ)-1)/2)
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (a+1))] with m hm
  change a+1 ≤ (m:ℝ) at hm
  push_cast
  linarith only [hm,Nat.cast_nonneg (α := ℝ) m]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
