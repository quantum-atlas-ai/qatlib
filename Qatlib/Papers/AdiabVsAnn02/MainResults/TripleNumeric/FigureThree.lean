/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Window
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The vertical scale of the 100-bit marker in Figure 3

The comparison specifies base ten and uses the centers of the diamonds
printed in the locked figure. Neither the unrounded plotting inputs nor a
choice of residual weighting for the fit are assumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

variable {n : ℕ}

open Matrix Finset Coherent Tunneling

namespace NumericTriple
open Real

/-- Horizontal and vertical centers in hundredths of the original drawing units. -/
def diamonds : List (ℕ × ℕ) :=
  [(179221,706246),(193179,696663),(207138,686976),(221044,677288),(235002,667496),
   (248961,657757),(262919,647913),(276877,638070),(290783,628174),(304742,618278),
   (318700,608330),(332658,598330),(346617,588330),(360523,578330),(374481,568278),
   (388439,558226),(402398,548121),(416356,538018),(430263,527913),(444221,517757),
   (458179,507601)]

/-- The final marker is the one above the 100-bit tick. -/
theorem marker : diamonds.getLast? = some (458179,507601) := by
  decide +kernel

/-- The vertical axis spans logarithmic values from −7 to −3.5. -/
def ordinate (y : ℕ) := -7+3.5*((y:ℝ)-494320)/220051

/-- Exact calibrated value of the last visible ordinate. -/
theorem plotted : ordinate 507601 = -2987747/440102 := by
  norm_num [ordinate]

/-- Integer comparisons for bracketing the physical base-ten logarithm. -/
theorem power_bounds :
    (10:ℕ)^10527 < 16249^2500 ∧ (16260:ℕ)^2500 < 10^10528 := by
  decide +kernel

/-- The true gap in the Hamiltonian units of Eq. (13) has base-ten
logarithm strictly inside the stated interval. -/
theorem physical_log :
    logb 10 (symGap 3 100) ∈ Set.Ioo (-4.7892:ℝ) (-4.7888) := by
  let z := (10:ℝ)^9*symGap 3 100
  have he : 16249 < z ∧ z < 16260 := by
    unfold z
    constructor <;> linarith only [minimum_interval.1,minimum_interval.2]
  have hp : 0 < z := by linarith only [he.1]
  have ha : (10:ℝ)^10527 < z^2500 :=
    lt_trans (by exact_mod_cast power_bounds.1)
      (pow_lt_pow_left₀ he.1 (by norm_num) (by decide))
  have hb : z^2500 < (10:ℝ)^10528 :=
    lt_trans (pow_lt_pow_left₀ he.2 hp.le (by decide)) (by exact_mod_cast power_bounds.2)
  have ht : (1:ℝ) < 10 := by norm_num
  have hu := logb_lt_logb ht (by positivity) ha
  have hv := logb_lt_logb ht (by positivity) hb
  have hg : 0 < symGap 3 100 := by linarith only [minimum_interval.1]
  have hz : logb 10 z = 9+logb 10 (symGap 3 100) := by
    rw [show z = (10:ℝ)^9*symGap 3 100 from rfl,
      logb_mul (by positivity) hg.ne',logb_pow,logb_self_eq_one ht]
    norm_num
  rw [logb_pow,logb_pow,hz,logb_self_eq_one ht] at hu hv
  push_cast at hu hv
  constructor <;> linarith only [hu,hv]

/-- In base ten the plotted value differs from the unscaled log-gap by
almost two units. Dividing by n before taking logs gives agreement to
within five ten-thousandths of a plotting unit. -/
theorem display_scale :
    1.999 < logb 10 (symGap 3 100)-ordinate 507601 ∧
      |logb 10 (symGap 3 100/100)-ordinate 507601| < 0.0005 := by
  have hg : 0 < symGap 3 100 := by linarith only [minimum_interval.1]
  have he : logb 10 100 = (2:ℝ) := by
    rw [show (100:ℝ) = 10^2 by norm_num,logb_pow,logb_self_eq_one (by norm_num)]
    norm_num
  rw [plotted,logb_div hg.ne' (by norm_num),he,abs_lt]
  exact ⟨by linarith only [physical_log.1],
    by linarith only [physical_log.1],by linarith only [physical_log.2]⟩

/-- Dividing by n changes the power parameter by one but leaves the
exponential coefficient of the fitted family unchanged. -/
theorem fit_scale (A p c x : ℝ) (hx : 0 < x) :
    A*x^p*exp (-c*x)/x = A*x^(p-1)*exp (-c*x) := by
  rw [rpow_sub_one hx.ne']
  ring

end NumericTriple

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
