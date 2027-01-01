/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Displacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frequency projections on both sides of a moving cutoff

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


/-- Complement of the low-frequency box among the nonzero modes. -/
def farModes (n d r : ℕ) [NeZero n] := (rest n d).filter fun m => ¬ maxNorm n m ≤ r

theorem core_displacement (γ t : ℝ) (w : V n d) (r : ℕ) :
    ∑ m ∈ core n d r, coeff γ w t m ^ 2 ≤ t^2 / (n:ℝ)^d := by
  let f := fun m => ‖Inner (mode m) (evolved γ w t - Uniform (V n d))‖ ^ 2
  have h : ∑ m, f m ≤ t^2 / (n:ℝ)^d :=
    (parseval_real (modes_unitary n d) _).trans_le (displacement_sq γ w t)
  have hu := (sum_le_sum_of_subset_of_nonneg (subset_univ (core n d r))
    (f := f) fun _ _ _ => sq_nonneg _).trans h
  apply le_trans _ hu
  apply le_of_eq
  refine sum_congr rfl fun m hm => ?_
  have h0 : m ≠ 0 := (mem_erase.mp (mem_filter.mp hm).1).1
  have h1 : Inner (mode m) (Uniform (V n d)) = 0 := by
    rw [← mode_zero,mode_orthogonal,ite_eq_right h0]
  unfold f
  rw [Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch.inner_sub_state,
    h1,sub_zero,coeff]

theorem weighted_cauchy (γ t : ℝ) (w : V n d) (r : ℕ) :
    (∑ m ∈ farModes n d r, coeff γ w t m)^2 ≤
      (∑ m ∈ farModes n d r, (energy m)⁻¹) *
        (∑ m, energy m * coeff γ w t m ^ 2) := by
  have he := sum_mul_sq_le_sq_mul_sq (farModes n d r) (fun m => (Real.sqrt (energy m))⁻¹)
    (fun m => Real.sqrt (energy m) * coeff γ w t m)
  have hx : ∀ m ∈ farModes n d r,
      (Real.sqrt (energy m))⁻¹ * (Real.sqrt (energy m) * coeff γ w t m) = coeff γ w t m :=
    fun m hm => inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (rest_pos (mem_filter.mp hm).1)).ne' _
  rw [sum_congr rfl hx] at he
  simp only [inv_pow,mul_pow,Real.sq_sqrt (energy_nonneg _)] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun m _ =>
    inv_nonneg.mpr (energy_nonneg m)))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun m _ _ =>
    mul_nonneg (energy_nonneg _) (sq_nonneg _))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
