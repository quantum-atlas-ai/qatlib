/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.UnionGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accounting for all choices of a subset with a given size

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


/-- Constants for bounded subsets and geometric decay for unbounded sizes. -/
def allowance (s : ℕ) : ℝ := if s < 1000 then (s:ℝ)^s else (9/10:ℝ)^s

/-- All coefficients in the union estimate are nonnegative. -/
theorem allowance_nonneg (s : ℕ) : 0 ≤ allowance s := by unfold allowance; split <;> positivity

/-- Re-express the inverse fraction of the vertices in this subset. -/
theorem CutData.inverse (h : CutData n k s) : (n:ℝ)/s = 1+ratio n s^2 := by
  have hp := h.positive
  exact (div_eq_iff (by positivity)).mpr h.ratio_sq.symm

/-- Cost estimate above the finite-size cutoff. The geometric factor
survives even after counting the possible choices of the subset. -/
theorem CutData.large_sets (h : CutData n k s) (hs : 1000 ≤ s) (hj : 10000*j ≤ s) :
    (n.choose s:ℝ) * weight (trials s) (ratio n s) (stage j)^2 * (1+ratio n s^2) ≤
      (9/10:ℝ)^s * (1+ratio n s)^(2*trials s) := by
  have hx := h.ratio_one
  have hp : 0 < ratio n s := by linarith
  have hn := subset_bound h.positive (show s ≤ n by have := h.half; omega)
  rw [h.inverse] at hn
  have hw := square_weight hx (by omega : 3 ≤ s) hj
  have hm : (3*((65/64:ℝ)^3))^s ≤ ((9/10:ℝ)*(7/2))^s :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hn hw (sq_nonneg _) (by positivity))
    (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (polynomial_gain hx hs hj) (by positivity))
  have hh := mul_le_mul_of_nonneg_right hm (show
    0 ≤ (1+ratio n s^2)^s*(1+ratio n s)^(14*stage j)*(1+ratio n s^2) by positivity)
  simp only [mul_pow] at hh ⊢
  exact le_trans (le_of_eq (by ring)) (le_trans hh (le_of_eq (by ring)))

/-- Below the cutoff the cut must have size zero. One extra binomial
power suffices to cover the number of subsets. -/
theorem CutData.small_sets (h : CutData n k s) (hs : 3 ≤ s) :
    (n.choose s:ℝ) * (1+ratio n s^2) ≤
      (s:ℝ)^s * (1+ratio n s)^(2*trials s) := by
  have hx := h.ratio_one
  have hp : 0 < ratio n s := by linarith
  have hn : (n.choose s:ℝ) ≤ (n:ℝ)^s := by exact_mod_cast Nat.choose_le_pow n s
  have ht : 1+ratio n s^2 ≤ (1+ratio n s)^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  have hh : (n:ℝ)^s = (s:ℝ)^s*(1+ratio n s^2)^s := by
    rw [← mul_pow,mul_comm,h.ratio_sq]
  rw [hh,mul_assoc,← pow_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) ht _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (extra_trial hs))

/-- Weight after multiplication by the size of the sampling universe
and the number of candidate cuts. -/
theorem CutData.weighted (h : CutData n k s) (hs : 3 ≤ s) (hj : 10000*j ≤ s) :
    (n:ℝ)*(n.choose s:ℝ)*weight (trials s) (ratio n s) (stage j)^2 ≤
      s*allowance s*(1+ratio n s)^(2*trials s) := by
  conv => lhs; lhs; lhs; rw [← h.ratio_sq]
  unfold allowance
  split
  · next hlt =>
    rw [show stage j = 0 by unfold stage; omega]
    simp only [weight,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_pow,mul_one]
    linarith [mul_le_mul_of_nonneg_left (h.small_sets hs) (Nat.cast_nonneg (α := ℝ) s)]
  · next hge =>
    linarith [mul_le_mul_of_nonneg_left (h.large_sets (by omega) hj)
      (Nat.cast_nonneg (α := ℝ) s)]

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
