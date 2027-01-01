/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.DetuningSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two parts of the detuning sum below criticality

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

def core (n d r : ℕ) [NeZero n] := (rest n d).filter fun m => maxNorm n m ≤ r

theorem split_bound [NeZero d] (hg : 0 < γ) (hd : 0 < δ)
    (hf : secular γ n d (-δ) = 1)
    (hs : (n:ℝ)^2 * δ ≤ max γ δ * (r:ℝ)^2) (w : V n d) :
    (n:ℝ)^d * δ * lowMass γ w * (latSum1 n d - γ) ≤
      δ * lowMass γ w * (∑ m ∈ core n d r, (energy m)⁻¹) + 2*γ := by
  obtain ⟨i,hi,he⟩ := low_at_level γ w hg hd hf
  rw [low,ite_eq_left (he.trans_lt (neg_neg_of_pos hd))] at hi
  have hp := mul_nonneg hd.le (mass_nonneg γ w i)
  have h0 : ∀ m ∈ rest n d, δ * mass γ w i * dropTerm γ δ m ≤
      δ * mass γ w i * (if maxNorm n m ≤ r then (energy m)⁻¹ else 0) +
        2*γ * share γ w i m := by
    intro m hm
    split
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (share_nonneg _ _ _ _))
      exact mul_le_mul_of_nonneg_left (sub_le_self _
        (mul_nonneg hg.le (inv_nonneg.mpr
          (add_pos (mul_pos hg (rest_pos hm)) hd).le))) hp
    · next hr =>
        rw [mul_zero,zero_add]
        exact outer_share hg hd he hm (outer_pole hg hd hs (lt_of_not_ge hr))
  have h1 := sum_le_sum h0
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_filter,← mul_sum] at h1
  have h2 := sum_le_sum_of_subset_of_nonneg (f := share γ w i)
    (subset_univ (rest n d)) (fun m _ _ => share_nonneg γ w i m)
  rw [share_sum] at h2
  rw [hi,core]
  linarith [mul_le_mul_of_nonneg_left (detuning_sum hg hd hf) hp,
    mul_le_mul_of_nonneg_left h2 hg.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
