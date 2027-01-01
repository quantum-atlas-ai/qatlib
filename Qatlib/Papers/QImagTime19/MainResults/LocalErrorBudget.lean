/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Theorem2.LocalApproximation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The one-dimensional error budget in the proof of Theorem 2

Equations (39)–(41) of [QImagTime19] use two estimates for the far and
near contributions. Here d = n = |S| = 1 and C = 1/2. The printed tail
bound fails, and the prescribed radius does not make the near expression
small. The two scalar expressions can be controlled with different radii.
This analysis does not assert a lower bound on the actual quantum error.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalErrorBudget

open Real Filter MeasureTheory Set
open scoped Topology

/-- Equation (39) specialized to one dimension, one step and C = 1/2. -/
def tail (r : ℝ) : ℝ := ∫ x in Ioi r, Real.exp (-x) * x

/-- Equation (40) with the same parameters and a one-site test region. -/
def near (r v : ℝ) : ℝ := (1 + r / 2) * 2 * Real.sqrt 2 * Real.exp (-v)

/-- The factor r+1 is necessary in the exact one-dimensional integral. -/
theorem tail_eq {r : ℝ} (hr : 0 ≤ r) : tail r = (r + 1) * Real.exp (-r) := by
  let f : ℝ → ℝ := fun x => -(x + 1) * Real.exp (-x)
  have hd (x : ℝ) (_ : x ∈ Ici r) : HasDerivAt f (Real.exp (-x) * x) x := by
    have h := (((hasDerivAt_id' x).add_const 1).neg).mul ((hasDerivAt_id' x).neg.exp)
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hp (x : ℝ) (hx : x ∈ Ioi r) : 0 ≤ Real.exp (-x) * x :=
    mul_nonneg (Real.exp_pos _).le (hr.trans hx.le)
  have h₁ : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f, add_mul] using (h₁.add Real.tendsto_exp_neg_atTop_nhds_zero).neg
  rw [tail, integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hf]
  simp [f]
  ring

/-- For any cutoff above one, the right side of Eq. (39) is too small
at δ = exp(−r), since here the proposed multiplier is just two. -/
theorem tail_failure {r : ℝ} (hr : 1 < r) : 2 * Real.exp (-r) < tail r := by
  rw [tail_eq (by linarith)]
  exact mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)

/-- With these one-dimensional parameters the printed width in
Eqs. (37) and (41) makes the entire near expression equal to one. -/
theorem printed_near {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) :
    near (Real.log (4 / ε)) (theorem2DomainWidth (1 / 2) 1 1 1 ε) = 1 := by
  have hl : 0 ≤ Real.log (4 / ε) := Real.log_nonneg (by
    rw [le_div_iff₀ he]
    linarith)
  have hw : theorem2DomainWidth (1 / 2) 1 1 1 ε =
      Real.log ((1 + Real.log (4 / ε) / 2) * 2 * Real.sqrt 2) := by
    norm_num [theorem2DomainWidth]
    congr 1
    ring
  rw [hw, near, Real.exp_neg, Real.exp_log (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

/-- At ε = 1/2, Eq. (41) gives δ = 1/8. Both intermediate estimates
can be checked on these very same parameters. -/
theorem equation41_counterexample :
    let δ := (1/2 : ℝ) / (8 * 1 * (1/2) * (2 * (1/2))^(1+1 : ℕ))
    let r := 2 * (1/2 : ℝ) * Real.log (1 / δ)
    let v := theorem2DomainWidth (1/2) 1 1 1 (1/2)
    δ = 1/8 ∧
    4 * 1 * (1/2) * (2 * (1/2))^(1+1 : ℕ) * δ < tail r ∧
    near r v = 1 ∧ (1/2 : ℝ) < near r v := by
  have ht : 1 < Real.log 8 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three.trans (by norm_num)
  have hf := tail_failure ht
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at hf
  have hn := printed_near (ε := 1/2) (by norm_num) (by norm_num)
  norm_num at hn hf ⊢
  exact ⟨hf,hn,by rw [hn]; norm_num⟩

/-- A larger cutoff and a separate precision factor in the logarithm
suffice for the sum of these two scalar contributions. -/
theorem repaired_budget {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 1) :
    let r := 2 * Real.log (4 / ε)
    let v := Real.log (4 * Real.sqrt 2 * (1 + r / 2) / ε)
    tail r + near r v ≤ ε := by
  intro r v
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (Real.log_nonneg (by
    rw [le_div_iff₀ he]
    linarith))
  have hnear : near r v = ε / 2 := by
    rw [near, show v = _ from rfl, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    ring
  have ht : tail r ≤ ε / 2 := by
    have hb : r + 1 ≤ 2 * Real.exp (r/2) := by
      linarith [Real.add_one_le_exp (r/2)]
    calc
      tail r = (r+1) * Real.exp (-r) := tail_eq hr
      _ ≤ 2 * Real.exp (r/2) * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = 2 * Real.exp (-(r/2)) := by
        rw [mul_assoc, ← Real.exp_add, show r/2 + -r = -(r/2) by ring]
      _ = ε / 2 := by
        rw [show r/2 = Real.log (4/ε) by dsimp [r]; ring,
          Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
        ring
  linarith

end Qatlib.Papers.QImagTime19.MainResults.LocalErrorBudget
