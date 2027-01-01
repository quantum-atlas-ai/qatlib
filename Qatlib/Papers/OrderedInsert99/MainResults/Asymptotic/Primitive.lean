/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic.Residual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# A continuous primitive through the removable endpoint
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


open Filter hiding pi
open Topology

/-- With the standard extension of sinc this takes value zero at the origin. -/
def primitive (x : ℝ) := log (Real.sinc x)

theorem primitive_ends : primitive 0 = 0 ∧ primitive (pi/2) = log (2/pi) := by
  have h : pi/2 ≠ 0 := by positivity
  simp [primitive, Real.sinc_of_ne_zero h]

theorem primitive_continuous : ContinuousOn primitive (Set.Icc 0 (pi/2)) := by
  apply Real.continuous_sinc.continuousOn.log
  intro x hx
  apply (Real.sinc_pos _).ne'
  rw [abs_of_nonneg hx.1]
  exact hx.2.trans_lt (by linarith [Real.pi_pos])

theorem primitive_derivative {x : ℝ} (h : x ∈ Ioc 0 (pi/2)) :
    HasDerivAt primitive (remainder x) x := by
  have hx := h.1
  have hs := sin_positive h
  have he : primitive =ᶠ[𝓝 x] (fun y => log (sin y / y)) := by
    filter_upwards [eventually_ne_nhds hx.ne'] with y hy
    rw [primitive, Real.sinc_of_ne_zero hy]
  have hd := ((Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx.ne').log
    (div_ne_zero hs.ne' hx.ne')
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  simp only [remainder, Pi.div_apply]
  field_simp

/-- A local midpoint-error bound telescoping at both endpoints. -/
theorem local_error {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ pi/2)
    (hx : x ∈ Set.Icc a b) :
    |(b-a)*remainder x - (primitive b - primitive a)| ≤
      (b-a)*(remainder a - remainder b) := by
  have hin : Set.Icc a b ⊆ Set.Icc 0 (pi/2) := fun _ hy => ⟨ha.trans hy.1, hy.2.trans hb⟩
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope primitive remainder hab
    (primitive_continuous.mono hin)
    (fun _ h => primitive_derivative ⟨ha.trans_lt h.1,h.2.le.trans hb⟩)
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at he
  rw [← he, mul_comm (remainder c), ← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr hab).le
  have band (z : ℝ) (hz : z ∈ Set.Icc a b) :
      remainder b ≤ remainder z ∧ remainder z ≤ remainder a :=
    ⟨decreasing (hin hz) (hin ⟨hab.le, le_rfl⟩) hz.2,
      decreasing (hin ⟨le_rfl, hab.le⟩) (hin hz) hz.1⟩
  exact abs_le.mpr (by constructor <;> linarith only [band x hx, band c ⟨hc.1.le,hc.2.le⟩])

end Qatlib.Papers.OrderedInsert99.MainResults.Asymptotic
