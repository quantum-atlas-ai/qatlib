/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.RateWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Express the rate window relative to equation (7)

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Tuning

variable {n k m : ℕ}

open ScalarModels

/-- Error relative to the second source prescription in search units. -/
def distance (n k m : ℕ) (γ : ℝ) :=
  Real.sqrt n * |γ/gammaC2 k n m - 1|

/-- The ratio to the reference and the ratio to (7) differ by a
factor between one and two. -/
theorem ratios (hn : 1 < n) (hk : 0 < k) (hm : 0 < m) (γ : ℝ) :
    let q := gammaC2 k n m / matching n k m
    1 ≤ q ∧ q ≤ 2 ∧
    deviation n k m γ - deviation n k m (gammaC2 k n m) =
      q * (γ/gammaC2 k n m-1) := by
  have hp : 1 ≤ (n:ℝ)-1 := by
    have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he := second hn hk hm
  unfold deviation at he
  dsimp only
  have hg : 0 < gammaC2 k n m := by unfold gammaC2; positivity
  refine ⟨by linarith [show 0 ≤ 1/((n:ℝ)-1) by positivity],
    by linarith [one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num) hp],?_⟩
  have hr := matching_pos hn hk hm
  unfold deviation
  field_simp
  ring

/-- Both relative errors control one another up to a term that
vanishes along every growing family. -/
theorem compare (hn : 1 < n) (hk : 0 < k) (hm : 0 < m) (γ : ℝ) :
    distance n k m γ ≤ mismatch n k m γ + mismatch n k m (gammaC2 k n m) ∧
    mismatch n k m γ ≤ 2*distance n k m γ + mismatch n k m (gammaC2 k n m) := by
  obtain ⟨ha,hb,he⟩ := ratios hn hk hm γ
  have hu := congrArg abs he
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ gammaC2 k n m / matching n k m)] at hu
  have h₀ := mul_le_mul_of_nonneg_right ha (abs_nonneg (γ/gammaC2 k n m-1))
  have h₁ := mul_le_mul_of_nonneg_right hb (abs_nonneg (γ/gammaC2 k n m-1))
  rw [one_mul,← hu] at h₀
  rw [← hu] at h₁
  unfold distance mismatch
  constructor
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h₀.trans (abs_sub _ _)) (Real.sqrt_nonneg _)
  rw [mul_left_comm,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h₁)

/-- The first prescription has a simple exact discrepancy from the second. -/
theorem first_distance (hn : 1 < n) (hk : 0 < k) (hm : 0 < m) :
    distance n k m (gammaC1 k) = Real.sqrt n * offset n k m := by
  have ht := total_pos hn hk m
  have hg : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have he : gammaC1 k/gammaC2 k n m - 1 = -offset n k m := by
    unfold gammaC1 gammaC2 offset
    field_simp
    unfold total
    ring
  rw [distance,he,abs_neg,abs_of_nonneg (by unfold offset; positivity)]

end Tuning

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
