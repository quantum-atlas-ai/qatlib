/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.FiniteLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Centered Bernoulli moments and the first occurrence of each edge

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r : ℕ} {p : unitInterval}

/-- The centered edge bit. -/
def fluctuation (p : unitInterval) (b : Bool) : ℝ := if b then 1-p else -(p:ℝ)

/-- Integer moments on a single edge. -/
def moment (p : unitInterval) (k : ℕ) :=
  (p:ℝ)*(1-p:ℝ)^k+(1-p:ℝ)*(-(p:ℝ))^k

/-- The first moment vanishes. -/
theorem moment_one (p : unitInterval) : moment p 1 = 0 := by
  unfold moment
  ring

/-- The variance of one unordered edge. -/
theorem moment_two (p : unitInterval) : moment p 2 = (p:ℝ)*(1-p:ℝ) := by
  unfold moment
  ring

/-- All higher moments are bounded in absolute value by the variance. -/
theorem moment_bound (p : unitInterval) (hk : 2 ≤ k) :
    |moment p k| ≤ (p:ℝ)*(1-p:ℝ) := by
  have hp := p.2.1
  have hq := sub_nonneg.mpr p.2.2
  unfold moment
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_of_nonneg hp,abs_of_nonneg hq]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq (by linarith) hk) hp)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp p.2.2 hk) hq)).trans_eq ?_
  ring

/-- A repeated edge pays the factor z only once. The extra factor x per
step can be balanced against the number of choices of a new vertex. -/
theorem moment_weight {x z : ℝ} (p : unitInterval) (hz : 0 ≤ z) (hx : 1 ≤ x)
    (hp : (p:ℝ) ≤ z*x^2) (k : ℕ) :
    |moment p k| ≤ (if k = 0 then 1 else z)*x^k := by
  by_cases hk : k = 0
  · subst k
    simp [moment]
  rw [ite_eq_right hk]
  by_cases he : k = 1
  · rw [he,moment_one,abs_zero,pow_one]
    exact mul_nonneg hz (by linarith)
  have hs : 2 ≤ k := by omega
  refine (moment_bound p hs).trans ?_
  have hu := mul_le_of_le_one_right p.2.1 (sub_le_self (1:ℝ) p.2.1)
  exact hu.trans (hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hs) hz))

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
