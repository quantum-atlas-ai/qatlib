/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.NegativeRoot
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FirstBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact finite-volume response, with the first moment retained

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real
variable [NeZero n] {γ x : ℝ}

/-- The energy corresponding to a scaled argument in a box of side n. -/
def scaledLevel (n : ℕ) (γ x : ℝ) := γ * (4 * π^2 * x / (n:ℝ)^2)

/-- Detuning measured from the actual reciprocal sum, in the units of (105). -/
def scaledDetuning (n d : ℕ) [NeZero n] (γ : ℝ) :=
  (n:ℝ)^d / (n:ℝ)^2 * (γ - latSum1 n d)

theorem scaledLevel_neg (hg : 0 < γ) (hx : x < 0) :
    scaledLevel n γ x < 0 := by
  have hn := NeZero.pos n
  exact mul_neg_of_pos_of_neg hg (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) hx) (by positivity))

theorem secular_split (hg : 0 < γ) (x : ℝ) :
    (n:ℝ)^d * (γ * secular γ n d (γ*x) - latSum1 n d) =
      (∑ m ∈ rest n d, ((energy m-x)⁻¹ - (energy m)⁻¹)) - x⁻¹ := by
  have hv := volume_pos n d
  have he (m : V n d) :
      (γ * dispersion (waveVector n m) - γ*x)⁻¹ = γ⁻¹ * (energy m - x)⁻¹ := by
    rw [← mul_sub,mul_inv]
    rfl
  rw [mul_sub,← mean_sum,secular]
  simp_rw [he,← mul_sum]
  rw [show (n:ℝ)^d * (γ * (((n:ℝ)^d)⁻¹ *
      (γ⁻¹ * ∑ m : V n d, (energy m - x)⁻¹))) =
      ∑ m : V n d, (energy m-x)⁻¹ by field_simp]
  rw [← add_sum_erase _ _ (mem_univ 0),energy_zero,zero_sub,inv_neg,rest,sum_sub_distrib]
  ring

theorem shiftTerm_resolvent {e : ℝ} (he : 0 < e) (hx : x < 0) :
    shiftTerm x (4 * π^2 / ((n:ℝ)^2 * e)) =
      4 * π^2 / (n:ℝ)^2 * ((e - 4 * π^2 * x / (n:ℝ)^2)⁻¹ - e⁻¹) := by
  have hn := NeZero.pos n
  have heq (a : ℝ) (ha : 0 < a) :
      shiftTerm x (a/e) = a * ((e - a*x)⁻¹ - e⁻¹) := by
    have hs : 0 < e - a*x := sub_pos.mpr ((mul_neg_of_pos_of_neg ha hx).trans he)
    rw [shiftTerm,show 1 - x*(a/e) = (e-a*x)/e by field_simp]
    rw [div_div_eq_mul_div,div_eq_mul_inv _ (e-a*x)]
    apply mul_right_cancel₀ hs.ne'
    simp only [mul_assoc,inv_mul_cancel₀ hs.ne',mul_one,sub_mul]
    field_simp
    ring
  rw [show 4*π^2/((n:ℝ)^2*e) = 4*π^2/(n:ℝ)^2/e by ring,
    show 4*π^2*x/(n:ℝ)^2 = 4*π^2/(n:ℝ)^2*x by ring]
  exact heq _ (by positivity)

/-- The exact counterpart to (100), (104) and (113). In particular, the
finite reciprocal sum is present with the same scale as the detuning. -/
theorem finiteResponse_exact (n d : ℕ) [NeZero n] (hg : 0 < γ) (hx : x < 0) :
    finiteResponse n d x = (n:ℝ)^d / (n:ℝ)^2 *
      (γ * secular γ n d (scaledLevel n γ x) - latSum1 n d) := by
  have hn := NeZero.pos n
  have hsum := modeKernel_tsum n d (shiftTerm x) (shiftTerm_zero x)
  rw [finiteResponse,modeResponse,hsum,scaledLevel,div_mul_eq_mul_div,secular_split hg]
  have hu : ∑ m ∈ rest n d, shiftTerm x (4 * π^2 / ((n:ℝ)^2 * energy m)) =
      4 * π^2 / (n:ℝ)^2 * ∑ m ∈ rest n d,
        ((energy m - 4 * π^2 * x / (n:ℝ)^2)⁻¹ - (energy m)⁻¹) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ hm => shiftTerm_resolvent (rest_pos hm) hx
  rw [hu]
  field_simp

theorem finiteResponse_balance (n d : ℕ) [NeZero n] (hg : 0 < γ) (hx : x < 0) :
    finiteResponse n d x - scaledDetuning n d γ = (n:ℝ)^d / (n:ℝ)^2 * γ *
      (secular γ n d (scaledLevel n γ x) - 1) := by
  rw [finiteResponse_exact n d hg hx,scaledDetuning]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
