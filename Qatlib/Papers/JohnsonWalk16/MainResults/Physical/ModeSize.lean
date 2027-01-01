/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.ModeRatios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform estimates for the actual near-root eigenvector components

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- The two-term critical rate lies between one third and one half over n. -/
theorem rate_interval (hn : 216 ≤ n) :
    1/(3*n) ≤ gammaC n ∧ gammaC n ≤ 1/(2*n) := by
  have hp : 0 < n := by linarith
  unfold gammaC
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  field_simp
  linarith

/-- The near-root eigenvector satisfies these explicit component bounds
independently of its overall scaling. -/
theorem components (hn : 216 ≤ n) (hl : near n lam) {v : Fin 3 → ℝ}
    (hv : Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam v) :
    |v 2| ≤ 3 / Real.sqrt n * |v 0| ∧ |v 1| ≤ 18/n * |v 0| := by
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨hg,hh⟩ := rate_interval hn
  have hg₀ : 0 < gammaC n := by unfold gammaC; positivity
  have hr : Real.sqrt n ≤ Real.sqrt (3*n) := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hu,hw⟩ := divisors hn hl
  have h₁ := (component_equations hv).2
  obtain ⟨ha,hb⟩ := displacement hn hl
  have h₂ : |v 2| ≤ 3 / Real.sqrt n * |v 0| := by
    rw [(ratios hn hl hv).1,abs_mul,abs_div,abs_of_pos hu,abs_of_pos
      (lt_of_lt_of_le (by positivity) ha)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine le_trans (div_le_div₀ (by positivity) hb (by positivity)
      (mul_le_mul hg hr hs.le hg₀.le)) ?_
    field_simp
    exact le_rfl
  refine ⟨h₂,?_⟩
  have he := congrArg abs h₁
  rw [abs_mul,abs_mul,abs_of_neg hw,abs_of_pos
    (by positivity : 0 < 2*gammaC n*Real.sqrt (2*n))] at he
  have tx := mul_le_mul_of_nonneg_right (show 1/3 ≤ -(lam+gammaC n*(2*n-17))
    by linarith only [pivot hn hl]) (abs_nonneg (v 1))
  have ht : Real.sqrt (2*n) ≤ 2*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact ⟨by positivity,by linarith⟩
  have hc := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 2)) ht (by positivity) (by positivity)) h₂
    (abs_nonneg _) (by positivity)
  have heq : 2 * (1/(2*n)) * (2*Real.sqrt n) * (3/Real.sqrt n * |v 0|) =
      6/n * |v 0| := by field_simp; ring
  rw [heq] at hc
  rw [show 18/n = 3*(6/n) by ring]
  linarith only [tx,he,hc]

/-- Normalization including the choice of the sign at the mark. -/
def oriented (v : Fin 3 → ℝ) := 0 < v 0 ∧ (v 0)^2 + (v 1)^2 + (v 2)^2 = 1

/-- A unit mode with positive marked coordinate has all coordinates at most one. -/
theorem unit_bounds {v : Fin 3 → ℝ} (h : oriented v) :
    |v 0| ≤ 1 ∧ |v 1| ≤ 1 ∧ |v 2| ≤ 1 := by
  have he := h.2
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

/-- The last two components vanish, and the first differs from one only
at order one over n. -/
theorem mode_error (hn : 216 ≤ n) (hl : near n lam) {v : Fin 3 → ℝ}
    (hv : Module.End.HasEigenvector (Hred0 (gammaC n) n).toLin' lam v) (ho : oriented v) :
    |v 0 - 1| ≤ 11/n ∧ |v 1| ≤ 18/n ∧ |v 2| ≤ 3/Real.sqrt n := by
  have hp : 0 < n := by linarith
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨a,b⟩ := components hn hl hv
  have hx := (unit_bounds ho).1
  have x : |v 1| ≤ 18/n := b.trans (mul_le_of_le_one_right (by positivity) hx)
  have y : |v 2| ≤ 3/Real.sqrt n := a.trans (mul_le_of_le_one_right (by positivity) hx)
  refine ⟨?_,x,y⟩
  have hu := pow_le_pow_left₀ (abs_nonneg _) x 2
  have hw := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs,div_pow] at hu
  rw [sq_abs,div_pow,Real.sq_sqrt hp.le] at hw
  have h₁ : 18^2/n^2 ≤ 2/n := by field_simp; linarith
  have ht : 2/n + 3^2/n = 11/n := by ring
  have hx₁ := (abs_le.mp hx).2
  have he := mul_nonneg ho.1.le (sub_nonneg.mpr hx₁)
  rw [abs_of_nonpos (by linarith : v 0 - 1 ≤ 0)]
  linarith only [he,ho.2,hu,hw,h₁,ht]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
