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
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Bounding the geometric block overhead and its stopping index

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

namespace Geometric

/-- Each completed test consumes at most two fixed calls plus a multiple
of the square root of the planned block length. -/
theorem price_bound (n i : ℕ) :
    price n i ≤ 2 + (Real.pi/4)*Real.exp ((i:ℝ)/2) := by
  apply (rotation_price _).trans
  gcongr
  have he : ((block n i).card:ℝ) ≤ Real.exp (i:ℝ) := by
    have h : (width i:ℝ) ≤ Real.exp 1 ^ i := Nat.floor_le (pow_nonneg (Real.exp_pos 1).le i)
    rw [← Real.exp_nat_mul, mul_one] at h
    exact (show ((block n i).card:ℝ) ≤ width i by exact_mod_cast block_size n i).trans h
  apply (Real.sqrt_le_iff).mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [sq,← Real.exp_add,add_halves]
  exact he

/-- The mark lies before the first price term beyond log x + 1. -/
theorem log_stage (x : Fin n) : (stage x:ℝ) ≤ Real.log ((x.val:ℝ)+1)+1 := by
  cases hs : stage x with
  | zero =>
    have h : 0 ≤ Real.log ((x.val:ℝ)+1) := Real.log_nonneg (by simp)
    simp only [Nat.cast_zero]
    linarith
  | succ i =>
    have hx := (mem_filter.mp ((belongs x _).mpr hs)).2.1
    change offset (i+1) ≤ x.val at hx
    rw [advance] at hx
    have hi : (width i:ℝ) ≤ x.val := by exact_mod_cast (show width i ≤ x.val by omega)
    have hf : Real.exp (i:ℝ) < (width i:ℝ)+1 := by
      change Real.exp (i:ℝ) < (⌊Real.exp 1 ^ i⌋₊:ℝ)+1
      rw [← Real.exp_nat_mul,mul_one]
      exact Nat.lt_floor_add_one _
    have hl := Real.log_le_log (Real.exp_pos _)
      (hf.trans_le (add_le_add hi (le_refl (1:ℝ)))).le
    rw [Real.log_exp] at hl
    push_cast
    linarith

/-- Explicit telescoping estimate with the lower endpoint retained. -/
theorem roots (m : ℕ) :
    ∑ i ∈ Finset.range m, Real.exp ((i:ℝ)/2) ≤ 2*(Real.exp ((m:ℝ)/2)-1) := by
  let f (k : ℕ) := Real.exp ((k:ℝ)/2)
  calc
    _ ≤ ∑ i ∈ Finset.range m, 2*(f (i+1) - f i) := by
      apply sum_le_sum
      intro j _
      have hf : f (j+1) = f j * Real.exp (1/2) := by
        simp only [f,Nat.cast_add,Nat.cast_one,add_div,Real.exp_add]
      rw [hf]
      change f j ≤ _
      have hp : 0 < f j := Real.exp_pos _
      linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/2)) hp.le]
    _ = _ := by rw [← Finset.mul_sum,sum_range_sub]; simp [f]

/-- Exponential cutoff estimate at the actual stopping round. -/
theorem stop (x : Fin n) :
    Real.exp (((stage x+1:ℕ):ℝ)/2) ≤ Real.exp 1 * Real.sqrt ((x.val:ℝ)+1) := by
  have hh : 0 < (x.val:ℝ)+1 := by positivity
  have he : Real.sqrt ((x.val:ℝ)+1) = Real.exp (Real.log ((x.val:ℝ)+1)/2) := by
    rw [← Real.log_sqrt hh.le,Real.exp_log (Real.sqrt_pos.mpr hh)]
  rw [he,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by push_cast;linarith only [log_stage x])

end Geometric
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
