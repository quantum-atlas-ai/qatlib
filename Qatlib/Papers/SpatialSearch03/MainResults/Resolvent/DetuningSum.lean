/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.DepthWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Controlling the signed distance below resonance by spectral mass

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


variable {γ δ : ℝ} {w i : V n d} {r : ℕ}

/-- Loss of the reciprocal first moment under a negative spectral shift. -/
def dropTerm (γ δ : ℝ) (m : V n d) := (energy m)⁻¹ - γ * (γ * energy m + δ)⁻¹

theorem detuning_sum (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1) :
    (n:ℝ)^d * (latSum1 n d - γ) ≤ ∑ m ∈ rest n d, dropTerm γ δ m := by
  have hn := volume_pos n d
  have hv : ∑ m : V n d, (γ * energy m + δ)⁻¹ = (n:ℝ)^d := by
    rw [secular,← div_eq_inv_mul,div_eq_iff hn.ne',one_mul] at hf
    simp only [sub_neg_eq_add] at hf
    exact hf
  have he := sum_le_sum_of_subset_of_nonneg (subset_univ (rest n d))
    (f := fun m => (γ * energy m + δ)⁻¹) (fun m _ _ =>
      inv_nonneg.mpr (add_nonneg (mul_nonneg hg.le (energy_nonneg m)) hd.le))
  rw [hv] at he
  unfold dropTerm
  rw [sum_sub_distrib,← mul_sum,mean_sum,mul_sub,mul_comm _ γ]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left he hg.le) _

theorem outer_share (hg : 0 < γ) (hd : 0 < δ) (hi : level γ w i = -δ)
    {m : V n d} (hm : m ∈ rest n d) (hu : δ ≤ γ * energy m) :
    δ * mass γ w i * dropTerm γ δ m ≤ 2 * γ * share γ w i m := by
  have he := rest_pos hm
  have hp := add_pos (mul_pos hg he) hd
  have h := share_law γ w i m
  rw [hi,neg_sq,sub_neg_eq_add] at h
  have hx : δ * mass γ w i * dropTerm γ δ m =
      ((γ * energy m + δ) / energy m) * share γ w i m := by
    unfold dropTerm
    field_simp
    linarith
  rw [hx]
  apply mul_le_mul_of_nonneg_right _ (share_nonneg _ _ _ _)
  rw [div_le_iff₀ he]
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
