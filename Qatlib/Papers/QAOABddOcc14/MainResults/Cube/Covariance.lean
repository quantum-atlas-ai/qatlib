/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Cube.Splice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite dependency bound for the variance of a sum of scores
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Cube

open scoped BigOperators

variable {ι α : Type} [Fintype α]

variable [Nonempty α]

/-- Covariance for two functions of a uniform finite sample. -/
def cov (f g : α → ℝ) : ℝ := (𝔼 x, f x * g x) - (𝔼 x, f x) * (𝔼 x, g x)

/-- Centering each summand gives the same covariance. -/
theorem cov_center (f g : α → ℝ) :
    (𝔼 x, (f x - (𝔼 y, f y)) * (g x - (𝔼 y, g y))) = cov f g := by
  simp only [sub_mul,mul_sub,Finset.expect_sub_distrib,← Finset.expect_mul,
    ← Finset.mul_expect,Fintype.expect_const,cov]
  ring

/-- Variance of any bounded signal. -/
theorem diagonal (f : α → ℝ) (hf : ∀ x, |f x| ≤ 1) : cov f f ≤ 1 := by
  have h : (𝔼 x, f x * f x) ≤ 1 := by
    refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    rw [← pow_two,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hf x)
  unfold cov
  nlinarith only [h,sq_nonneg (𝔼 x, f x)]

/-- The individual covariance in a pair of bounded signals is at most one. -/
theorem cov_le (f g : α → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    cov f g ≤ 1 := by
  have hd : 0 ≤ (𝔼 x, (f x - (𝔼 y, f y) - (g x - (𝔼 y, g y)))^2) :=
    Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have he (x y : ℝ) : (x-y)^2 = x*x - 2*(x*y) + y*y := by ring
  simp_rw [he,Finset.expect_add_distrib,
    Finset.expect_sub_distrib,← Finset.mul_expect,cov_center] at hd
  linarith only [hd,diagonal f hf,diagonal g hg]

/-- Variance of a finite sum expanded over ordered pairs. -/
theorem expansion (S : Finset ι) (f : ι → α → ℝ) :
    (𝔼 x, ((∑ i ∈ S, f i x) - (𝔼 y, ∑ i ∈ S, f i y))^2) =
      ∑ i ∈ S, ∑ j ∈ S, cov (f i) (f j) := by
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.sum_sub_distrib,pow_two,Finset.sum_mul,Finset.mul_sum,
    Finset.expect_sum_comm,cov_center]

end Qatlib.Papers.QAOABddOcc14.MainResults.Cube
