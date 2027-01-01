/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BiasedPricing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cheapest bias for a fixed cap when error is not constrained

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

variable {a b : ℝ}

/-- Below one half, both the prefactor and the geometric ratio decrease. -/
theorem low (h : a ≤ b) (hb : b ≤ 1/2) (n : ℕ) :
    priceAt b n ≤ priceAt a n := by
  have hx := monotone (sq_nonneg (1-2*b))
    (show (1-2*b)^2 ≤ (1-2*a)^2 by nlinarith) n
  have ht : 0 ≤ series ((1-2*b)^2) n :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  unfold priceAt
  exact add_le_add_right (mul_le_mul (by linarith) hx ht (by linarith)) _

/-- Above one half the numerator of the quotient decreases and its denominator
increases. -/
theorem high (ha : 1/2 ≤ a) (h : a ≤ b) (hb : b ≤ 1) (n : ℕ) :
    priceAt b n ≤ priceAt a n := by
  have hx := pow_le_pow_left₀ (sq_nonneg (1-2*a))
    (show (1-2*a)^2 ≤ (1-2*b)^2 by nlinarith) n
  have hz := pow_le_one₀ (sq_nonneg (1-2*b)) (show (1-2*b)^2 ≤ 1 by nlinarith) (n:=n)
  have hp : 0 < a := by linarith
  rw [price_eq (hp.trans_le h).ne',price_eq hp.ne',pow_mul,pow_mul]
  exact add_le_add_right (div_le_div₀ (by linarith) (by linarith) (by linarith)
    (by linarith)) _

/-- No differentiability assumption is needed, and the result covers both
degeneracies. This optimization compares query counts alone. -/
theorem antitone (h : a ≤ b) (hb : b ≤ 1) (n : ℕ) :
    priceAt b n ≤ priceAt a n := by
  rcases le_total b (1/2) with hu | hu
  · exact low h hu n
  rcases le_total (1/2) a with hl | hl
  · exact high hl h hb n
  exact le_trans (high le_rfl hu hb n) (low hl le_rfl n)

/-- For a known f, the deterministic active coin costs the least at a fixed
cap, without a constraint on residual error. -/
theorem fastest (hf : f ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    priceAt f n ≤ priceAt (r*f) n :=
  antitone (mul_le_of_le_one_left hf.1 hr.2) hf.2 _

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
