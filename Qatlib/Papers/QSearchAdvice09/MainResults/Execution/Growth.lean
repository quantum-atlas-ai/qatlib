/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Loop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Costs of geometric blocks for an arbitrary fixed growth ratio

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

namespace Geometric.Family
variable (b : Ratio)

theorem base_pos : 0 < b.val := zero_lt_one.trans b.property

theorem root_gt : 1 < Real.sqrt b.val :=
  lt_of_not_ge (fun h => b.property.not_ge (Real.sqrt_le_one.mp h))

theorem root_power (j : ℕ) : Real.sqrt (b.val ^ j) = Real.sqrt b.val ^ j := by
  have hs : (Real.sqrt b.val ^ j)^2 = b.val^j := by
    rw [← pow_mul,mul_comm j, pow_mul,Real.sq_sqrt (base_pos b).le]
  exact le_antisymm (Real.sqrt_le_iff.mpr ⟨by positivity,hs.ge⟩)
    (Real.le_sqrt_of_sq_le hs.le)

/-- Pay for the integer Grover step and its single confirmation. -/
theorem block_price (n j : ℕ) : price b n j ≤ 3 * Real.sqrt b.val ^ j := by
  have hm : ((block b n j).card:ℝ) ≤ b.val^j :=
    (Nat.cast_le.mpr (block_size b n j)).trans (Nat.floor_le (pow_nonneg (base_pos b).le _))
  have ht := Real.sqrt_le_sqrt hm
  rw [root_power] at ht
  have hp := mul_le_mul_of_nonneg_right Real.pi_le_four
    (Real.sqrt_nonneg (((block b n j).card):ℝ))
  refine (rotation_price _).trans ?_
  linarith only [ht,hp,one_le_pow₀ (root_gt b).le (n := j)]

/-- The preceding full block gives the scale of the position. -/
theorem reached_width (x : Fin n) :
    Real.sqrt b.val ^ (stage b x + 1) ≤ b.val * Real.sqrt ((x.val:ℝ)+1) := by
  have hp := base_pos b
  have h1 : 1 ≤ Real.sqrt ((x.val:ℝ)+1) := Real.one_le_sqrt.mpr (by simp)
  cases hs : stage b x with
  | zero =>
    rw [zero_add,pow_one]
    have h := mul_le_mul_of_nonneg_right (root_gt b).le (Real.sqrt_nonneg b.val)
    rw [one_mul,Real.mul_self_sqrt hp.le] at h
    exact h.trans (le_mul_of_one_le_right hp.le h1)
  | succ j =>
    have hx := (mem_filter.mp ((belongs b x _).mpr hs)).2.1
    rw [advance] at hx
    have hj : (width b j:ℝ) ≤ x.val := by exact_mod_cast (show width b j ≤ x.val by omega)
    have hw : b.val ^ j ≤ (x.val:ℝ)+1 := (Nat.lt_floor_add_one _).le.trans
      (add_le_add hj le_rfl)
    have hh := Real.sqrt_le_sqrt hw
    rw [root_power] at hh
    rw [show j.succ + 1 = j+2 by omega,pow_add,Real.sq_sqrt hp.le,mul_comm]
    exact mul_le_mul_of_nonneg_left hh hp.le

end Geometric.Family
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
