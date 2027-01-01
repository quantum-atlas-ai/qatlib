/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BinomialCut
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Numerical bounds for the small-cut union estimate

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


/-- Every sufficiently small crossing count lies in the increasing
half of the comparison polynomial. -/
theorem small_stage (hs : 3 ≤ s) (hj : 10000*j ≤ s) : stage j ≤ trials s/2 := by
  unfold stage trials
  omega

/-- The number of available trials is large enough to leave a
power beyond the cost of selecting a bounded set. -/
theorem extra_trial (hs : 3 ≤ s) : s+1 ≤ trials s := by unfold trials; omega

/-- For large sets a small boundary leaves almost three powers
of the normalized factor per vertex. -/
theorem spare_exponent (hs : 1000 ≤ s) (hj : 10000*j ≤ s) :
    59*s ≤ 20*(2*trials s-14*stage j-2) := by
  unfold trials stage
  omega

/-- A binomial upper bound for the number of locations of an s-set. -/
theorem subset_bound (hs : 0 < s) (hn : s ≤ n) :
    (n.choose s:ℝ) ≤ (3*((n:ℝ)/s))^s := by
  have hp : 0 < n := hs.trans_le hn
  have hq : 0 < (s:ℝ)/n := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos hq s)
  have he : (3*((n:ℝ)/s))^s*((s:ℝ)/n)^s = 3^s := by
    rw [← mul_pow,show 3*((n:ℝ)/s)*((s:ℝ)/n)=3 by field_simp]
  rw [he]
  refine (weight_le hq.le hn).trans ?_
  have ht : 1+(s:ℝ)/n ≤ Real.exp ((s:ℝ)/n) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) ht n).trans ?_
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity),
    show (s:ℝ) = (s:ℝ)*1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

/-- Absorb the initial binomial coefficient at the small crossing count. -/
theorem initial_weight (hx : 1 ≤ x₀) (hr : r ≤ L) :
    weight L x₀ r ≤ (65/64:ℝ)^L*(1+x₀)^(7*r) := by
  have hp : 0 < x₀ := by linarith
  have ht := weight_le (show (0:ℝ) ≤ 1/64 by norm_num) hr
  rw [show (1:ℝ)+1/64=65/64 by norm_num] at ht
  have hu : 64*x₀ ≤ (1+x₀)^7 := by
    have he : (64:ℝ) ≤ (1+x₀)^6 :=
      le_trans (by norm_num : (64:ℝ) ≤ 2^6) (pow_le_pow_left₀ (by norm_num) (by linarith) 6)
    rw [pow_succ]
    exact mul_le_mul he (by linarith) hp.le (by positivity)
  rw [pow_mul]
  have he : weight L x₀ r = weight L (1/64) r * (64*x₀)^r := by
    rw [weight,weight,mul_assoc,← mul_pow,show (1:ℝ)/64*(64*x₀)=x₀ by ring]
  rw [he]
  exact mul_le_mul ht (pow_le_pow_left₀ (by positivity) hu r) (by positivity) (by positivity)

/-- Weighted terms squared after absorbing the bias. -/
theorem square_weight (hx : 1 ≤ x₀) (hs : 3 ≤ s) (hj : 10000*j ≤ s) :
    weight (trials s) x₀ (stage j)^2 ≤
      ((65/64:ℝ)^3)^s * (1+x₀)^(14*stage j) := by
  have hl : stage j ≤ trials s := by have := small_stage hs hj; omega
  have ht : 0 < x₀ := by linarith
  refine (pow_le_pow_left₀ (by unfold weight; positivity) (initial_weight hx hl) 2).trans ?_
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,show 7*stage j*2=14*stage j by omega]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by unfold trials; omega)) (by positivity)

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
