/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochError
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rational polynomial witness for the first half at duration twelve

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

namespace Witness

/-- Common denominator for all three polynomials. The coefficients are the
order-ten expansion at x = 0 of the real equation with x = 4s - 1 and center
data (9518, -2148, 2188) / 10000. Only the residual identities below are used. -/
def D : ℝ := 14680064000000

/-- Numerator of the X approximation. -/
def p (x : ℝ) :=
  13972484915200 - 2364958310400*x - 2402117222400*x^2 - 206988902400*x^3 +
  693710438400*x^4 - 26986659840*x^5 - 156481920000*x^6 + 50385438720*x^7 +
  10578217680*x^8 - 11486408400*x^9 + 2511988875*x^10

/-- Numerator of the Y approximation. -/
def q (x : ℝ) :=
  -3153277747200 - 3252368179200*x + 2424412569600*x^2 + 1275376435200*x^3 -
  1455287500800*x^4 + 203432140800*x^5 + 266831953920*x^6 - 153997632000*x^7 +
  16160731200*x^8 + 17332453800*x^9 - 8852932152*x^10

/-- Numerator of the Z approximation. -/
def r (x : ℝ) :=
  3211998003200 + 7094874931200*x + 2476435046400*x^2 - 2631401472000*x^3 -
  262821888000*x^4 + 846185840640*x^5 - 258197990400*x^6 - 63971112960*x^7 +
  68327329680*x^8 - 16873318800*x^9 - 2687747265*x^10

/-- The leading powers in the residual are x¹⁰ and x¹¹. -/
def tail (a b x : ℝ) := (a+b*x)*x^10

/-- Full normalized approximate trajectory. -/
def approx : Curve := ⟨fun s => p (4*s-1)/D,fun s => q (4*s-1)/D,fun s => r (4*s-1)/D⟩

/-- The polynomial has no exceptional times. -/
theorem smooth : Regular approx := by
  unfold Regular approx p q r
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

/-- Exact initial comparison with the required unit vector. -/
theorem first (u : Curve) (h : u.x 0 = 1 ∧ u.y 0 = 0 ∧ u.z 0 = 0) :
    Real.sqrt (separation u approx 0) ≤ 1/1024 := by
  rw [Real.sqrt_le_iff,separation,h.1,h.2.1,h.2.2]
  norm_num [approx,p,q,r,D]

/-- The numerical margin here is an exact rational inequality. -/
theorem last : approx.x (1/2) - approx.z (1/2) < -3/50 := by
  norm_num [approx,p,r,D]

/-- Pointwise residual estimate, uniform through the first half. -/
theorem small {a b : ℝ} (hc : |a|+|b| ≤ D/64) (hs : s ∈ Ioo (0:ℝ) (1/2)) :
    |tail a b (4*s-1)/D| ≤ 1/64 := by
  have hx : |4*s-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
  rw [abs_div,abs_of_pos (show 0 < D by unfold D; norm_num),
    div_le_iff₀ (show 0 < D by unfold D; norm_num),tail,abs_mul,abs_pow]
  refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans ?_
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_of_le_one_right (abs_nonneg b) hx]

end Witness

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
