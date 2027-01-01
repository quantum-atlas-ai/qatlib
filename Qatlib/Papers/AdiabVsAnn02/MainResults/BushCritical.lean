/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushSquares
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bifurcation parameter of Figure 8

The critical product is the positive root of v²+4v=1. It is reached
when the symmetric solution meets the two exchanged solutions of
the bush effective potential in Eq. (45).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation

open Real

/-- Product of the two half-angle cotangents at the split. -/
def productAtSplit : ℝ := √5 - 2

/-- Their common value at the split. -/
def rootAtSplit : ℝ := √productAtSplit

/-- Critical ratio s/(1−s). -/
def ratioAtSplit : ℝ := 2/rootAtSplit

/-- Exact critical interpolation parameter of the two-angle potential. -/
def critical : ℝ := ratioAtSplit / (1+ratioAtSplit)

/-- The critical product lies on the circle at zero discriminant. -/
theorem product_identity : productAtSplit^2 + 4*productAtSplit = 1 := by
  unfold productAtSplit
  linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- The common critical cotangent is strictly between 0.485 and 0.486. -/
theorem root_bracket : 485/1000 < rootAtSplit ∧ rootAtSplit < 486/1000 := by
  have h₁ : 2236/1000 < √(5:ℝ) := by rw [lt_sqrt (by norm_num)]; norm_num
  have h₂ : √(5:ℝ) < 22361/10000 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have hp : 0 ≤ productAtSplit := by unfold productAtSplit; linarith
  rw [rootAtSplit,lt_sqrt (by norm_num),sqrt_lt hp (by norm_num)]
  unfold productAtSplit
  constructor
  · linarith
  · linarith

/-- The common cotangent is positive. -/
theorem root_pos : 0 < rootAtSplit := (by norm_num : (0:ℝ) < 485/1000).trans root_bracket.1

/-- The critical product is positive. -/
theorem product_pos : 0 < productAtSplit := sqrt_pos.mp root_pos

/-- The exact critical value rounds to 0.805 at three decimal places. -/
theorem critical_bracket : 1609/2000 < critical ∧ critical < 161/200 := by
  have hp := root_pos
  have he : critical = 2/(rootAtSplit+2) := by
    unfold critical ratioAtSplit
    field_simp
  rw [he,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [root_bracket.1,root_bracket.2]

/-- Relate the ratio parameter to the linear interpolation of Eq. (43). -/
theorem before_iff {s : ℝ} (hs : s < 1) :
    s/(1-s) ≤ ratioAtSplit ↔ s ≤ critical := by
  have hp : 0 < ratioAtSplit := div_pos zero_lt_two root_pos
  rw [critical,div_le_iff₀ (sub_pos.mpr hs),le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

private theorem quartic :
    rootAtSplit^4 + 2*ratioAtSplit*rootAtSplit^3 = 1 ∧
    rootAtSplit^4 + 4*rootAtSplit^2 = 1 := by
  have h : rootAtSplit^2 = productAtSplit := sq_sqrt product_pos.le
  have hx : rootAtSplit^4 + 4*rootAtSplit^2 = 1 := by
    rw [show rootAtSplit^4 = (rootAtSplit^2)^2 by ring,h,product_identity]
  refine ⟨?_,hx⟩
  have he : 2*ratioAtSplit*rootAtSplit^3 = 4*rootAtSplit^2 := by
    have hp := root_pos
    unfold ratioAtSplit
    field_simp; norm_num
  rw [he,hx]

/-- In the first phase a root of the symmetric stationary equation
exists in the interval required for a global lower bound. -/
theorem symmetric_root {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ ratioAtSplit) :
    ∃ z ∈ Set.Icc rootAtSplit 1, z^4+2*t*z^3=1 ∧ 0 ≤ z^4+4*z^2-1 := by
  let f (z : ℝ) := z^4 + 2*t*z^3
  have hcont : Continuous f := by unfold f; fun_prop
  have hp := root_pos
  have hlow : f rootAtSplit ≤ 1 := by
    unfold f
    linarith [quartic.1,mul_le_mul_of_nonneg_right hle (pow_nonneg hp.le 3)]
  have hhigh : 1 ≤ f 1 := by unfold f; simp [ht]
  have hw : rootAtSplit ≤ 1 := by linarith [root_bracket.2]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hw hcont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f rootAtSplit) (f 1) from ⟨hlow,hhigh⟩)
  refine ⟨z,hz,he,?_⟩
  linarith [quartic.2,pow_le_pow_left₀ hp.le hz.1 4,pow_le_pow_left₀ hp.le hz.1 2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Bifurcation
