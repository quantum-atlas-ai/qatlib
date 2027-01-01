/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.SourceMainTheorem
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.OrderedCommutatorAlpha
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Factorial coefficients for the trajectory commutator majorant
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The scalar exponential coefficient, retaining its factorial. -/
def weight (x : ℝ) (n : ℕ) : ℝ := x^n / n.factorial

/-- All coefficients at a nonnegative input are nonnegative. -/
theorem weight_nn {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ weight x n := by
  unfold weight
  positivity

/-- Adding one letter convolves its exponential coefficients
with those of the remaining prefix. -/
theorem convolution (a b : ℝ) (n : ℕ) :
    (∑ j : Fin (n+1), weight a j * weight b (n-j.val)) = weight (a+b) n := by
  have h : (∑ u ∈ Finset.antidiagonal n, weight a u.1 * weight b u.2) =
      weight (a+b) n := by
    unfold weight
    rw [(Commute.all a b).add_pow' n,Finset.sum_div]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hu,
      ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_add_choose,smul_eq_mul]
    field_simp [Nat.factorial_ne_zero]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range] at h
  exact h

/-- The tail plus all proper splits exhaust every order. -/
theorem split_weight (a b : ℝ) (n : ℕ) :
    weight a n + (∑ j : Fin n, weight a j * weight b (n-j.val)) = weight (a+b) n := by
  rw [← convolution,Fin.sum_univ_castSucc,add_comm]
  simp [weight]

/-- Exponential coefficients tend to zero at every fixed real argument. -/
theorem weight_zero (a : ℝ) : Tendsto (weight a) atTop (𝓝 0) := by
  have h : Summable (weight a) := by
    simpa only [smul_eq_mul,inv_mul_eq_div,weight] using!
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).summable
  exact h.tendsto_atTop_zero

/-- A direct factorial bound sufficient for the large-index branch
of the majorant in Eq. (4), with no rounding of the index ratio. -/
theorem weight_one_le {n : ℕ} (hn : 0 < n) :
    weight 1 n ≤ (3/(n:ℝ))^n := by
  rw [weight,one_pow,div_pow,le_div_iff₀ (by positivity),one_div,inv_mul_eq_div]
  have h := Real.pow_div_factorial_le_exp n (by positivity) n
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [show (n:ℝ) = (n:ℝ) * 1 by ring,Real.exp_nat_mul] at h
  simpa only [mul_one] using h.trans (pow_le_pow_left₀ (Real.exp_pos _).le he n)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
