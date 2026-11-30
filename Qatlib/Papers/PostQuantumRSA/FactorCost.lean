/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Leading cost exponents for small-factor search

We formalize the parameter comparison in [BernsteinHeningerLouValenta2017],
Section 2 ([locked manuscript](https://cr.yp.to/papers/pqrsa-20170419.pdf)).
Let `L = exp(sqrt(log(y) * log(log(y))))` for a factor-size limit `y`. The model takes
the leading exponents of the per-curve ring cost and the classical or quantum evaluation
count as inputs. The classical minimizing exponent is `sqrt 2`, as in the total-cost
formula and summary of Section 2. The preceding sentence's printed value of one is
inconsistent with its displayed classical expression. The quantum minimizing exponent
is one. All comparisons are for leading cost expressions. The curve statistics, success
probability, lower-order terms, and any security claim are outside the model.
-/

namespace Qatlib.Papers.PostQuantumRSA

/-- The smoothness scale as a function of the logarithm of the factor-size limit. -/
def factorScale (logLimit : ℝ) : ℝ :=
  Real.exp (Real.sqrt (logLimit * Real.log logLimit))

/-- Increasing the factor-size limit increases the model's scale on the stated asymptotic domain. -/
theorem factor_scale_mono (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    factorScale a ≤ factorScale b := by
  apply Real.exp_le_exp.mpr
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hab (Real.log_le_log (by linarith) hab)
    (Real.log_nonneg ha) (by linarith)

/-- A trial exponent combines per-curve cost `c` with an evaluation exponent `α / c`. -/
def trialExponent (α c : ℝ) : ℝ := c + α / c

/-- Multiplying per-curve cost by the evaluation count adds their leading exponents.
The prescribed per-curve and evaluation scalings are model inputs. -/
theorem ring_work_le (scale α c curveWork evaluations : ℝ)
    (hscale : 0 < scale) (heval : 0 ≤ evaluations)
    (hcurve : curveWork ≤ scale ^ c) (hcount : evaluations ≤ scale ^ (α / c)) :
    curveWork * evaluations ≤ scale ^ trialExponent α c := by
  rw [trialExponent, Real.rpow_add hscale]
  exact mul_le_mul hcurve hcount heval (Real.rpow_nonneg hscale.le _)

/-- The optimal leading exponent for positive trial parameters is at least twice the
square root of the evaluation factor. -/
theorem twice_sqrt_le_trial_exponent (α c : ℝ) (hα : 0 ≤ α) (hc : 0 < c) :
    2 * Real.sqrt α ≤ trialExponent α c := by
  have hs := Real.sq_sqrt hα
  have hgap := sq_nonneg (c - Real.sqrt α)
  calc
    _ ≤ (c ^ 2 + α) / c := (le_div_iff₀ hc).mpr (by nlinarith only [hs, hgap])
    _ = _ := by
      unfold trialExponent
      field_simp

/-- The lower bound on the exponent is attained when the two contributions balance. -/
theorem trial_exponent_at_sqrt (α : ℝ) (hα : 0 < α) :
    trialExponent α (Real.sqrt α) = 2 * Real.sqrt α := by
  have hs : α / Real.sqrt α = Real.sqrt α :=
    (div_eq_iff (Real.sqrt_pos.2 hα).ne').mpr
      (by rw [← pow_two, Real.sq_sqrt hα.le])
  rw [trialExponent, hs]
  ring

/-- The classical trial exponent has the stated `sqrt 2` lower bound. -/
theorem classical_exponent_minimum (c : ℝ) (hc : 0 < c) :
    Real.sqrt 2 ≤ c + 1 / (2 * c) := by
  have hs : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
    calc
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (1 / 2) := by
        rw [Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
      _ = _ := by
        rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2)]
        norm_num
  simpa only [trialExponent, div_div, hs] using
    twice_sqrt_le_trial_exponent (1 / 2) c (by norm_num) hc

/-- The quantum evaluation exponent has a factor of two less than the classical
one. The resulting minimum is one. -/
theorem quantum_exponent_minimum (c : ℝ) (hc : 0 < c) :
    1 ≤ c + 1 / (4 * c) := by
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := twice_sqrt_le_trial_exponent (1 / 4) c (by norm_num) hc
  rw [trialExponent, div_div, hs] at h
  linarith

/-- At the optimized exponents, the quantum resource charge is bounded by the
classical one when its charge per ring operation is no larger. The conversion
between bit and qubit operation units is a premise. -/
theorem optimized_charged_work_le (scale quantumCharge classicalCharge : ℝ)
    (hscale : 1 ≤ scale) (hq : quantumCharge ≤ classicalCharge) (hc : 0 ≤ classicalCharge) :
    quantumCharge * scale ≤ classicalCharge * scale ^ Real.sqrt 2 := by
  have hs : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  calc
    _ ≤ classicalCharge * scale := mul_le_mul_of_nonneg_right hq (by linarith)
    _ = classicalCharge * scale ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hscale hs) hc

/-- The classical bound is attained at the parameter printed in Section 2
of [BernsteinHeningerLouValenta2017]. The exact value is strictly greater
than the printed minimum of one. -/
theorem classical_exponent_at_reported_parameter :
    let c : ℝ := 1 / Real.sqrt 2
    0 < c ∧ c + 1 / (2 * c) = Real.sqrt 2 ∧ 1 < Real.sqrt 2 := by
  dsimp only
  have hroot : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨one_div_pos.mpr hroot, ?_, ?_⟩
  · field_simp
    nlinarith
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

end Qatlib.Papers.PostQuantumRSA
