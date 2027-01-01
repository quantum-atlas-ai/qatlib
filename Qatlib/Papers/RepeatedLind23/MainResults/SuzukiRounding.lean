/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.LieSchedule

@[expose] public section

/-!
# An explicit root and integer segment count for even order

The linear
threshold bounds the exponential prefactor. A `p`-th root controls the
remaining polynomial when the product has order `p`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator


/-- A sufficient real count for order `p`, total local mass `x` and
operator-norm tolerance `δ/2`. -/
def threshold (p : ℕ) (x δ : ℝ) :=
  max x ((4 * Real.exp 1 * x ^ (p+1) / δ) ^ (1 / (p : ℝ)))

/-- Positive integer rounding of the local count. -/
def subdivisions (p : ℕ) (x δ : ℝ) := positiveCeil (threshold p x δ)

theorem root_bound {p : ℕ} (hp : 0 < p) {z r : ℝ} (hz : 0 ≤ z)
    (h : z ^ (1 / (p : ℝ)) ≤ r) : z ≤ r ^ p := by
  have hn : (p : ℝ) ≠ 0 := by positivity
  have he : (z ^ (1 / (p : ℝ))) ^ p = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz, one_div, inv_mul_cancel₀ hn, Real.rpow_one]
  exact he.ge.trans (pow_le_pow_left₀ (Real.rpow_nonneg hz _) h p)

theorem rounded_bound {p : ℕ} (hp : 0 < p) {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) :
    let r := subdivisions p x δ
    0 < r ∧ (r : ℝ) ≤ threshold p x δ + 1 ∧
    2 * r * Real.exp (x / r) * (x / r) ^ (p+1) / ((p+1).factorial : ℝ) ≤ δ/2 := by
  let r := subdivisions p x δ
  have hr : 0 < r := positiveCeil_pos _
  have hu : threshold p x δ ≤ r := positiveCeil_ge _
  have hl : x ≤ threshold p x δ := le_max_left _ _
  have hr' : 0 < (r : ℝ) := by positivity
  have hb : 4 * Real.exp 1 * x ^ (p+1) / δ ≤ (r : ℝ) ^ p :=
    root_bound hp (by positivity) ((le_max_right _ _).trans hu)
  have he : Real.exp (x/r) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one hr').mpr (hl.trans hu))
  have hf : (1 : ℝ) ≤ (p+1).factorial := by exact_mod_cast (Nat.factorial_pos (p+1))
  refine ⟨hr,positiveCeil_le (hx.trans hl),?_⟩
  calc
    _ ≤ 2 * r * Real.exp (x / r) * (x / r) ^ (p+1) :=
      div_le_self (by positivity) hf
    _ ≤ 2 * r * Real.exp 1 * (x / r) ^ (p+1) := by gcongr
    _ = 2 * Real.exp 1 * x ^ (p+1) / (r : ℝ) ^ p := by
      rw [div_pow, pow_succ (r : ℝ)]
      field_simp
    _ ≤ δ/2 := by
      rw [div_le_iff₀ hd] at hb
      rw [div_le_iff₀ (by positivity)]
      linarith

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
