/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Error budgets for filtered fractions

The numerator and denominator of an estimated overlap receive separate deterministic tolerances.
The bounds control normalization, rescaling and their composition before counting the dyadic work.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace Qatlib.Concepts.FiniteUpdates.OverlapBounds

/-- The filtered overlap fraction is stable under the two counting errors. -/
theorem filteredBias {m a c x η : ℝ} (hm : 0 < m) (hη : 0 ≤ η)
    (hη' : η ≤ 1/12) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : |a - m| ≤ η*m) (hc : |c - x*m| ≤ η*m) :
    |c/a - x| ≤ 3*η := by
  have hma : m - η*m ≤ a := by linarith [(abs_le.mp ha).1]
  have ha' : 0 < a := by nlinarith [mul_le_mul_of_nonneg_right hη' hm.le]
  have hId : c/a - x = ((c - x*m) - x*(a-m))/a := by
    field_simp [ha'.ne']
    ring
  rw [hId, abs_div, abs_of_pos ha', div_le_iff₀ ha']
  calc
    _ ≤ |c-x*m| + |x*(a-m)| := by
      simpa only [← sub_eq_add_neg, abs_neg] using
        abs_add_le (c-x*m) (-(x*(a-m)))
    _ ≤ η*m + η*m := by
      rw [abs_mul, abs_of_nonneg hx]
      have hmul := mul_le_mul_of_nonneg_right hx' (abs_nonneg (a-m))
      linarith
    _ ≤ 3*η*a := by
      have htwo : 2*m ≤ 3*a := by
        nlinarith [mul_le_mul_of_nonneg_right hη' hm.le]
      nlinarith [mul_le_mul_of_nonneg_left htwo hη]

/-- Rescaling by the nominal filtered population adds at most two units of error. -/
theorem rescaleBias {m b x η : ℝ} (hm : 0 < m) (hη : 0 ≤ η)
    (hη' : η ≤ 1/12) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hb : |b - m| ≤ η*m) : |m/b*x - x| ≤ 2*η := by
  have hmb : m - η*m ≤ b := by linarith [(abs_le.mp hb).1]
  have hb' : 0 < b := by nlinarith [mul_le_mul_of_nonneg_right hη' hm.le]
  have hId : m/b*x - x = (-(b-m)*x)/b := by
    field_simp [hb'.ne']
    ring
  rw [hId, abs_div, abs_of_pos hb', div_le_iff₀ hb', abs_mul, abs_neg,
    abs_of_nonneg hx]
  have hmul := mul_le_mul_of_nonneg_left hx' (abs_nonneg (b-m))
  have htwo : m ≤ 2*b := by
    nlinarith [mul_le_mul_of_nonneg_right hη' hm.le]
  nlinarith [mul_le_mul_of_nonneg_left htwo hη]

/-- Two finite-precision probabilities recover the calibrated rare-event fraction. -/
theorem calibration {t c η z w wHat p pHat : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hη : 0 ≤ η) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (hwHat : c/2 ≤ wHat) (hp : p = w*t*z)
    (hpHat : |pHat-p| ≤ c*η*t/4) (hw : |w-wHat| ≤ c*η/8) :
    |pHat/wHat/t-z| ≤ η := by
  have hwpos : 0 < wHat := by linarith
  have hId : pHat/wHat/t-z = ((pHat-p)+(w-wHat)*t*z)/(wHat*t) := by
    rw [hp]
    field_simp [hwpos.ne', ht.ne']
    ring
  have hprod : 0 < wHat*t := mul_pos hwpos ht
  rw [hId, abs_div, abs_of_pos hprod, div_le_iff₀ hprod]
  calc
    _ ≤ |pHat-p| + |(w-wHat)*t*z| := abs_add_le _ _
    _ ≤ c*η*t/4 + c*η*t/4 := by
      rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hz]
      have h1 := mul_le_mul_of_nonneg_right hw ht.le
      have h2 := mul_le_mul_of_nonneg_right h1 hz
      have hn : 0 ≤ c*η/8*t :=
        mul_nonneg (div_nonneg (mul_nonneg hc.le hη) (by norm_num)) ht.le
      have h3 := mul_le_mul_of_nonneg_left hz' hn
      linarith
    _ ≤ η * (wHat * t) := by
      have h1 := mul_le_mul_of_nonneg_right hwHat ht.le
      nlinarith [mul_le_mul_of_nonneg_left h1 hη]

/-- The four conditional errors compose to the scalar overlap fraction error. -/
theorem composeErrors {x filtered sample scaled output η : ℝ}
    (hf : |filtered-x| ≤ 3*η) (hs : |sample-filtered| ≤ η)
    (hr : |scaled-sample| ≤ 2*η) (ho : |output-scaled| ≤ η) :
    |output-x| ≤ 7*η := by
  have h1 := abs_sub_le output scaled x
  have h2 := abs_sub_le scaled sample x
  have h3 := abs_sub_le sample filtered x
  linarith

/-- The dyadic schedule balances preprocessing and search work in integer units. -/
theorem dyadic_work (u prep outer : ℕ) (hp : prep ≤ 4*u) (ho : outer ≤ 8*u) :
    u*prep + outer*(prep+u) ≤ 44*u^2 := by
  calc
    _ ≤ u*(4*u) + (8*u)*(4*u+u) :=
      Nat.add_le_add (Nat.mul_le_mul_left u hp)
        (Nat.mul_le_mul ho (Nat.add_le_add_right hp u))
    _ = _ := by ring

end Qatlib.Concepts.FiniteUpdates.OverlapBounds
