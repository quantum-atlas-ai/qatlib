/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Transforms.PolynomialCalc.EndpointFilter
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Even threshold filter for the overlap projection

[StreamlineTDA22], Section 5.4 selects the singular-value-one space of
the product of the kernel and image projectors. A normalized even
Chebyshev polynomial preserves the endpoint and suppresses all singular
values at least one gap below it. Its degree has a uniform inverse
square-root dependence on that gap.
-/

set_option autoImplicit false

open Polynomial
open Qatlib.Concepts.PolynomialCalc.ChebyshevScale
open Qatlib.Concepts.PolynomialCalc.EndpointFilter (cosh_le_inv_one_sub_half_sq)

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- The degree parameter of the even normalized overlap filter. -/
noncomputable def overlapOrder (g ε : ℝ) : ℕ := ⌈Real.log (2 / ε) / Real.sqrt g⌉₊

/-- An even Chebyshev polynomial rescaled to equal one at the unit singular value. -/
noncomputable def overlapPoly (g ε : ℝ) : Polynomial ℝ :=
  let c := (1 - g)⁻¹
  let T := Chebyshev.T ℝ (2 * (overlapOrder g ε : ℤ))
  C (T.eval c)⁻¹ * T.comp (C c * X)

private theorem overlap_eval (g ε x : ℝ) :
    (overlapPoly g ε).eval x =
      ((Chebyshev.T ℝ (2 * (overlapOrder g ε : ℤ))).eval (1 - g)⁻¹)⁻¹ *
        (Chebyshev.T ℝ (2 * (overlapOrder g ε : ℤ))).eval ((1 - g)⁻¹ * x) := by
  simp [overlapPoly]

/-- The filter satisfies the parity required for a right singular-value transform. -/
theorem overlap_even (g ε x : ℝ) : (overlapPoly g ε).eval (-x) = (overlapPoly g ε).eval x := by
  rw [overlap_eval, overlap_eval, mul_neg, Chebyshev.T_eval_neg, Int.negOnePow_two_mul]
  simp

/-- The threshold polynomial of Section 5.4 preserves singular value one,
is bounded by one everywhere on the signal interval, and suppresses the
rest of the spectrum to `ε` at an explicit uniform degree budget. -/
theorem overlap_gap_filter {g ε : ℝ} (hg₀ : 0 < g) (hg₁ : g < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let p := overlapPoly g ε
    p.eval 1 = 1 ∧ (∀ x, |x| ≤ 1 → |p.eval x| ≤ 1) ∧
      (∀ x, |x| ≤ 1 - g → |p.eval x| ≤ ε) ∧
      (p.natDegree : ℝ) ≤ 2 * (Real.log (2 / ε) / Real.sqrt g + 1) := by
  let n := overlapOrder g ε
  let c := (1 - g)⁻¹
  let T := Chebyshev.T ℝ (2 * (n : ℤ))
  have hbase : 0 < 1 - g := sub_pos.mpr hg₁
  have hc₀ : 0 < c := inv_pos.mpr hbase
  have hc₁ : 1 ≤ c := by
    dsimp [c]
    rw [inv_eq_one_div, le_div_iff₀ hbase]
    linarith
  have hroot : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg₀
  have hroot₁ : Real.sqrt g ≤ 1 := Real.sqrt_le_one.mpr hg₁.le
  have hcLo : Real.cosh (Real.sqrt g) ≤ c := by
    have h := cosh_le_inv_one_sub_half_sq hroot.le hroot₁
    rw [Real.sq_sqrt hg₀.le] at h
    exact h.trans (by
      rw [show c = 1 / (1 - g) from inv_eq_one_div _]
      exact div_le_div_of_nonneg_left zero_le_one hbase (by linarith))
  have harc : Real.sqrt g ≤ Real.arcosh c := by
    have h := (Real.arcosh_le_arcosh (Real.cosh_pos _) hc₀).mpr hcLo
    rwa [Real.arcosh_cosh hroot.le] at h
  have hT : T.eval c = Real.cosh (2 * (n : ℝ) * Real.arcosh c) := by
    have h := Chebyshev.T_real_cosh (Real.arcosh c) (2 * (n : ℤ))
    rw [Real.cosh_arcosh hc₁] at h
    simpa [T] using h
  have hT₀ : 0 < T.eval c := hT ▸ Real.cosh_pos _
  have hratio : 1 < 2 / ε :=
    (one_lt_div hε₀).mpr (hε₁.trans (by norm_num))
  have hlog : 0 ≤ Real.log (2 / ε) := (Real.log_pos hratio).le
  have hceil : Real.log (2 / ε) / Real.sqrt g ≤ (n : ℝ) := Nat.le_ceil _
  have hphase : Real.log (2 / ε) ≤ 2 * (n : ℝ) * Real.arcosh c := by
    calc
      _ ≤ (n : ℝ) * Real.sqrt g := (div_le_iff₀ hroot).mp hceil
      _ ≤ (n : ℝ) * Real.arcosh c := mul_le_mul_of_nonneg_left harc (Nat.cast_nonneg n)
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg n) (Real.arcosh_nonneg hc₁)]
  have hrec : (T.eval c)⁻¹ ≤ ε := by
    have hexp := Real.exp_le_exp.mpr hphase
    rw [Real.exp_log (by positivity : 0 < 2 / ε)] at hexp
    have htwice : 2 / ε ≤ 2 * T.eval c := by
      rw [hT, Real.cosh_eq]
      linarith [Real.exp_pos (-(2 * (n : ℝ) * Real.arcosh c))]
    rw [inv_eq_one_div, div_le_iff₀ hT₀]
    nlinarith [(div_le_iff₀ hε₀).mp htwice]
  have heval (x : ℝ) : (overlapPoly g ε).eval x = (T.eval c)⁻¹ * T.eval (c * x) :=
    overlap_eval g ε x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval, mul_one, inv_mul_cancel₀ hT₀.ne']
  · intro x hx
    have hscaled : |c * x| ≤ c := by
      rw [abs_mul, abs_of_pos hc₀]
      exact mul_le_of_le_one_right hc₀.le hx
    rw [heval, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT₀.le)]
    calc
      _ ≤ (T.eval c)⁻¹ * T.eval c :=
        mul_le_mul_of_nonneg_left (abs_T_le_T_of_abs_le _ (by positivity) hc₁ hscaled)
          (inv_nonneg.mpr hT₀.le)
      _ = 1 := inv_mul_cancel₀ hT₀.ne'
  · intro x hx
    have hscaled : |c * x| ≤ 1 := by
      rw [abs_mul, abs_of_pos hc₀]
      exact (mul_le_mul_of_nonneg_left hx hc₀.le).trans_eq (inv_mul_cancel₀ hbase.ne')
    rw [heval, abs_mul, abs_of_nonneg (inv_nonneg.mpr hT₀.le)]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hT₀.le)
      (abs_T_le_one_of_abs_le_one _ _ hscaled)).trans hrec
  · have hdeg : (overlapPoly g ε).natDegree ≤ 2 * n := by
      change (C (T.eval c)⁻¹ * T.comp (C c * X)).natDegree ≤ _
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_comp_le.trans
      have hinner : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      have houter : T.natDegree = 2 * n := by
        simp [T, Chebyshev.natDegree_T, Int.natAbs_mul]
      rw [houter]
      simpa only [mul_one] using Nat.mul_le_mul_left (2 * n) hinner
    calc
      _ ≤ (2 : ℝ) * n := by exact_mod_cast hdeg
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg hlog hroot.le)).le
        (by norm_num)

end Qatlib.Papers.StreamlineTDA22.MainResults
