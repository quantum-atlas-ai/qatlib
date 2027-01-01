/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Typical
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A logarithmic cutoff and explicit tail convergence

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Integer cutoff for the trace and entry moments, with natural log. -/
def depth (n : ℕ) := ⌈Real.log n⌉₊

/-- The cutoff diverges with graph order. -/
theorem depth_limit : Tendsto depth atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- For all sufficiently large graphs the cutoff is positive. -/
theorem depth_eventually : ∀ᶠ n : ℕ in atTop, 0 < depth n :=
  depth_limit.eventually (eventually_gt_atTop 0)

/-- A convenient upper bound for the cardinality in terms of the cutoff. -/
theorem order_depth (hn : 0 < n) : (n:ℝ) ≤ 3^depth n := by
  have hu : Real.log n ≤ (depth n:ℝ) := Nat.le_ceil _
  have ht := Real.exp_le_exp.mpr hu
  rw [Real.exp_log (by positivity),← mul_one (depth n:ℝ),Real.exp_nat_mul] at ht
  exact ht.trans (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _)

/-- Rounding adds at most one, eventually at most a factor of two. -/
theorem depth_upper : ∀ᶠ n : ℕ in atTop, (depth n:ℝ) ≤ 2*Real.log n := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  unfold depth
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log n)]

/-- Polynomial factors in k do not spoil the geometric tail. -/
theorem geometric_limit :
    Tendsto (fun k : ℕ => ((k:ℝ)+1)*(3/4:ℝ)^k) atTop (𝓝 0) := by
  have hr : (0:ℝ) ≤ 3/4 := by norm_num
  have hl : (3/4:ℝ) < 1 := by norm_num
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hl).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hl)
  simpa only [pow_one,add_zero,add_mul,one_mul] using ht

/-- With the chosen depth the union bound tends to zero. -/
theorem tail_limit : Tendsto (fun n => tailSize n (depth n)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold tailSize; positivity)
    ?_ (geometric_limit.comp depth_limit)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n:ℝ)*(depth n+1)*(1/4:ℝ)^depth n ≤ (↑(depth n)+1)*(3/4:ℝ)^depth n
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (order_depth hn) (by positivity)) (by positivity)).trans_eq ?_
  rw [show (3/4:ℝ) = 3*(1/4) by norm_num,mul_pow]
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
