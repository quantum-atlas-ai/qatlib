/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CenteredZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A controlled small-momentum expansion of the finite dispersion

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- The error in (37) before summation. The lower bound is uniform over the
entire Brillouin zone. The final term tends to zero for every fixed frequency. -/
theorem scaledEnergy_bounds (hn : 0 < n) {m : Frequency d} (hm : inZone n m) :
    16 * frequencySq m ≤ scaledEnergy n m ∧
    scaledEnergy n m ≤ 4 * π^2 * frequencySq m ∧
    4 * π^2 * frequencySq m - scaledEnergy n m ≤
      4 * π^4 * (frequencySq m)^2 / (n:ℝ)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h1,h2,h3⟩ := angular_band (modeChart_mem hn hm)
  unfold parabola at h2 h3
  rw [show ‖modeChart n m‖^4 = (‖modeChart n m‖^2)^2 by ring] at h3
  rw [modeChart_sq] at h1 h2 h3
  have ha : (n:ℝ)^2 * (frequencySq m / (n:ℝ)^2) = frequencySq m := by field_simp
  have hb : (n:ℝ)^2 * (frequencySq m / (n:ℝ)^2)^2 =
      (frequencySq m)^2 / (n:ℝ)^2 := by field_simp
  have h := sq_nonneg (n:ℝ)
  have hx := mul_le_mul_of_nonneg_left h1 h
  have hy := mul_le_mul_of_nonneg_left (sub_nonneg.mp h2) h
  have hz := mul_le_mul_of_nonneg_left h3 h
  rw [mul_left_comm _ (16:ℝ),ha] at hx
  rw [mul_left_comm _ (4*π^2),ha] at hy
  rw [mul_sub,mul_left_comm _ (4*π^2),ha,mul_left_comm _ (4*π^4),hb,
    ← mul_div_assoc] at hz
  exact ⟨hx,hy,hz⟩

/-- Termwise asymptotic statement for (37) with a fixed integer vector. -/
theorem scaledEnergy_limit (m : Frequency d) :
    Tendsto (fun n : ℕ => scaledEnergy n m) atTop (𝓝 (4*π^2 * frequencySq m)) := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hl := ha.const_div_atTop (4 * π^4 * (frequencySq m)^2)
  have hc := (tendsto_const_nhds (x:=4*π^2 * frequencySq m)).sub hl
  rw [sub_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, inZone_eventually m] with n hn h
    exact sub_le_comm.mp (scaledEnergy_bounds hn h).2.2
  · filter_upwards [eventually_gt_atTop 0, inZone_eventually m] with n hn h
    exact (scaledEnergy_bounds hn h).2.1

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
