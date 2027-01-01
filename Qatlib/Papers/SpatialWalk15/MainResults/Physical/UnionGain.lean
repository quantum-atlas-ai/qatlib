/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutNumerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform gain for all large sets irrespective of the side ratio

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {x₀ Z : ℝ} {N : ℕ → ℝ}


/-- Numerical comparison near and far from a balanced cut. The
integer powers avoid logarithms at extreme aspect ratios. -/
theorem power_gain (hx : 1 ≤ x₀) :
    ((7/2:ℝ)*(1+x₀^2))^20 ≤ (1+x₀)^59 := by
  have hp : 0 < x₀ := by linarith
  by_cases hu : 1+x₀ ≤ 9
  · have hh : 4*(1+x₀^2) ≤ (1+x₀)^3 := by
      linarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x₀^2+3 by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < 1+x₀ by positivity)
    rw [← pow_succ]
    refine le_trans ?_ (show (4*(1+x₀^2))^20 ≤ (1+x₀)^60 by
      simpa only [← pow_mul] using (pow_le_pow_left₀ (by positivity) hh 20))
    rw [mul_pow,mul_pow,mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu
      (by positivity)).trans (by norm_num)) (by positivity)
  have hh : (7/2:ℝ)^20 ≤ (1+x₀)^19 :=
    (by norm_num : (7/2:ℝ)^20 ≤ 9^19).trans
      (pow_le_pow_left₀ (by norm_num) (le_of_not_ge hu) _)
  have ht : 1+x₀^2 ≤ (1+x₀)^2 := by nlinarith
  rw [mul_pow,show 59=19+2*20 by decide,pow_add,pow_mul]
  exact mul_le_mul hh (pow_le_pow_left₀ (by positivity) ht _) (by positivity) (by positivity)

/-- Amplify the power gap to the required set size. -/
theorem polynomial_gain (hx : 1 ≤ x₀) (hs : 1000 ≤ s) (hj : 10000*j ≤ s) :
    ((7/2:ℝ)*(1+x₀^2))^s * (1+x₀)^(14*stage j) * (1+x₀^2) ≤
      (1+x₀)^(2*trials s) := by
  have hp : 0 < x₀ := by linarith
  let T := 2*trials s-14*stage j-2
  have ht := spare_exponent hs hj
  have hh : ((7/2:ℝ)*(1+x₀^2))^s ≤ (1+x₀)^T := by
    by_contra! h
    have hi := pow_lt_pow_left₀ h (by positivity) (by decide : 20 ≠ 0)
    rw [← pow_mul,← pow_mul,mul_comm s 20,pow_mul _ 20 s] at hi
    have hu := pow_le_pow_left₀ (by positivity) (power_gain hx) s
    rw [← pow_mul (1+x₀)] at hu
    exact hi.not_ge (hu.trans (pow_le_pow_right₀ (by linarith) (by unfold T; omega)))
  have hg : 1+x₀^2 ≤ (1+x₀)^2 := by nlinarith
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (1+x₀)^(14*stage j) by positivity)) hg (by positivity) (by positivity)) ?_
  rw [← pow_add,← pow_add,show T+14*stage j+2 = 2*trials s by unfold T; omega]

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
