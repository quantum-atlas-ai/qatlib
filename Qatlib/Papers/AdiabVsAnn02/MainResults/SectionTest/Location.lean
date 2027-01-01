/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Enclosure
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Interval for the optimizing time offset in physical units

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

open Bifurcation

/-- The quadratic coefficient decreases with the scaled time offset,
with a slope determined by the algebraic bifurcation point. -/
theorem slope_bounds : -2.18494 ≤ secondPower ∧ secondPower ≤ -2.18493 := by
  have hp := root_pos
  have hl : 0 < lo := by norm_num [lo]
  have hlo := bracket.1
  have hhi := bracket.2
  have hu : 0 < hi := hp.trans_le hhi
  let g (x : ℝ) := (1+x^2)^2*(x+2)*(x^2+2)
  have ha : g lo ≤ g rootAtSplit := by unfold g;gcongr
  have hb : g rootAtSplit ≤ g hi := by unfold g;gcongr
  have he : 2.18493*(8*hi) ≤ g lo := by norm_num [g,lo,hi]
  have hf : g hi ≤ 2.18494*(8*lo) := by norm_num [g,lo,hi]
  rw [second_formula]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    unfold g at hb hf
    linarith only [hb,hf,hlo]
  rw [div_le_iff₀ (by positivity)]
  unfold g at ha he
  linarith only [ha,he,hhi]

/-- The scalar minimizers lie to the left of the bifurcation time on
the rescaled axis. -/
theorem optimizer_offset (h : splitting x = leading) :
    -0.093038 < x ∧ x < -0.092945 := by
  have hh : separation (secondPower*x) = leading := by
    rwa [separation_eq,time_value]
  obtain ⟨hl,hu⟩ := near_sample hh
  obtain ⟨ha,hb⟩ := slope_bounds
  have hx : x < 0 := by
    by_contra! hp
    linarith only [hl,mul_nonpos_of_nonpos_of_nonneg second_neg.le hp]
  constructor
  · linarith only [hu,mul_le_mul_of_nonpos_right hb hx.le]
  linarith only [hl,mul_le_mul_of_nonpos_right ha hx.le]

/-- Every actual finite path minimizer eventually lies inside this
interval of signed grid offsets. -/
theorem minimizing_offsets :
    ∀ᶠ n in atTop, ∀ s, optimal n s →
      -0.093039 < offset n s ∧ offset n s < -0.092944 := by
  filter_upwards [minimizing_times (by norm_num : (0:ℝ) < 0.000001)] with n hn
  intro s hs
  obtain ⟨x,hx,he⟩ := hn s hs
  obtain ⟨ha,hb⟩ := optimizer_offset hx
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  constructor <;> linarith only [ha,hb,hl,hu]

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
