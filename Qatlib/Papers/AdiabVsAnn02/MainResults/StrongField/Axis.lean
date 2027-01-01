/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Layer
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous choices of leaf and root axes

For a field multiplier at least one, the two elementary polarization
maps have a fixed pair ordered by the stronger root coupling. Their
construction does not require a continuous selection as the path varies.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Matrix Coherent Tunneling BushGap Finset
variable {n : ℕ} {d s : ℝ}

open Real

/-- One-site splitting for positive transverse scale a and longitudinal
bias b. -/
def split (a b : ℝ) := √(a^2+b^2)

/-- Longitudinal polarization in the minimizing one-site state. -/
def tilt (a b : ℝ) := b / split a b

/-- Nonzero transverse coupling prevents a degeneracy. -/
theorem split_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : 0 < split a b := by
  unfold split
  positivity

/-- The two components of the axis give a unit vector. -/
theorem circle {a : ℝ} (ha : 0 < a) (b : ℝ) :
    tilt a b ^ 2 + (a/split a b)^2 = 1 := by
  rw [tilt,div_pow,div_pow,← add_div,split,sq_sqrt (by positivity),
    add_comm (b^2),div_self (by positivity)]

/-- A nonnegative longitudinal shift has polarization between zero
and one, strictly below the fully polarized value. -/
theorem tilt_range {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    tilt a b ∈ Set.Ico (0:ℝ) 1 := by
  refine ⟨div_nonneg hb (split_pos ha _).le,?_⟩
  exact (div_lt_one (split_pos ha b)).mpr
    (lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos ha]))

/-- Decreasing the transverse coupling and increasing the longitudinal
shift can only increase polarization. -/
theorem tilt_mono {a b x y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hxy : x ≤ y) : tilt b x ≤ tilt a y := by
  rw [tilt,tilt,div_le_div_iff₀ (split_pos (ha.trans_le hab) _) (split_pos ha _)]
  have hb := ha.trans_le hab
  have hy := hx.trans hxy
  apply le_of_sq_le_sq _ (mul_nonneg hy (split_pos hb _).le)
  rw [mul_pow,mul_pow,split,split,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hh := pow_le_pow_left₀ (mul_nonneg hx ha.le) (mul_le_mul hxy hab ha.le hy) 2
  linarith only [hh]

/-- Continuity on the whole longitudinal line. -/
theorem continuous_tilt {a : ℝ} (ha : 0 < a) : Continuous (tilt a) :=
  continuous_id.div (show Continuous (split a) by unfold split; fun_prop)
    (fun b => (split_pos ha b).ne')

/-- The leaf response to root polarization z. -/
def leaf (s z : ℝ) := tilt (2*(1-s)) (s*(1-z))

/-- The root response to leaf polarization z. -/
def root (d s z : ℝ) := tilt (2*d*(1-s)) (s*(1-z))

/-- Ordered polarizations, obtained by two scalar intermediate value
arguments on a closed interval. -/
theorem axes (hd : 1 ≤ d) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    ∃ p q : ℝ, 0 ≤ q ∧ q ≤ p ∧ p < 1 ∧ p = leaf s q ∧ q = root d s p := by
  have ha : 0 < 2*(1-s) := by linarith [hs.2]
  have hb : 2*(1-s) ≤ 2*d*(1-s) := by
    linarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hs.2.le)]
  have hL : Continuous (leaf s) := (continuous_tilt ha).comp (by fun_prop)
  have hR : Continuous (root d s) := (continuous_tilt (ha.trans_le hb)).comp (by fun_prop)
  have hq {z : ℝ} (hz : z ≤ 1) : leaf s z ∈ Set.Ico (0:ℝ) 1 :=
    tilt_range ha (mul_nonneg hs.1 (sub_nonneg.mpr hz))
  have hz : (0:ℝ) ∈ Set.Icc (leaf s 1-1) (leaf s 0-0) :=
    ⟨sub_nonpos.mpr (hq le_rfl).2.le,by simpa using (hq zero_le_one).1⟩
  obtain ⟨z,hz',he⟩ := intermediate_value_Icc' zero_le_one (hL.sub continuous_id).continuousOn hz
  have hzl : leaf s z = z := sub_eq_zero.mp he
  have hg : root d s (leaf s z) ≤ z := by
    rw [hzl]
    exact (tilt_mono ha hb (mul_nonneg hs.1 (sub_nonneg.mpr hz'.2)) le_rfl).trans_eq hzl
  have hr : 0 ≤ root d s (leaf s 0) :=
    (tilt_range (ha.trans_le hb) (mul_nonneg hs.1
      (sub_nonneg.mpr (hq zero_le_one).2.le))).1
  have h₀ : (0:ℝ) ∈ Set.Icc (root d s (leaf s z)-z) (root d s (leaf s 0)-0) :=
    ⟨sub_nonpos.mpr hg,by simpa using hr⟩
  obtain ⟨q,hq',h⟩ := intermediate_value_Icc' hz'.1
    ((hR.comp hL).sub continuous_id).continuousOn h₀
  refine ⟨leaf s q,q,hq'.1,hq'.2.trans ?_,(hq (hq'.2.trans hz'.2)).2,rfl,(sub_eq_zero.mp h).symm⟩
  exact hzl.symm.trans_le (tilt_mono ha le_rfl (mul_nonneg hs.1 (sub_nonneg.mpr hz'.2))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hq'.2 1) hs.1))

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
