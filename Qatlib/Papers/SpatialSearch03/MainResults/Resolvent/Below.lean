/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SplitBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A linear detuning bound below the critical coupling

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

def infraredFactor (d : ℕ) := 3^d * boxFactor d ^ 2

theorem infraredFactor_nonneg (d : ℕ) : 0 ≤ infraredFactor d :=
  mul_nonneg (by positivity) (sq_nonneg _)

theorem below_mass (hdim : 3 ≤ d) (hg : 0 < γ) (hd : 0 < δ)
    (hf : secular γ n d (-δ) = 1) (w : V n d) :
    (n:ℝ)^d * δ * lowMass γ w * (latSum1 n d - γ) ≤
      infraredFactor d * (γ+1) + 2*γ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s,hs,_,he,hm⟩ := depth_width hg hd hf w
  have hh := infrared (n := n) (S := core n d s) hdim hs (by
    intro m hh
    obtain ⟨hx,hy⟩ := mem_filter.mp hh
    exact ⟨maxNorm_pos_of_ne_zero (mem_erase.mp hx).1,hy⟩)
  have hm0 := lowMass_nonneg γ w
  have hs' : max γ δ ≤ γ+1 := max_le (by linarith) (by linarith [depth_le_one hg hd hf])
  apply (split_bound hg hd hf he w).trans
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg hd.le hm0)).trans
  have he' := he.trans (mul_le_mul_of_nonneg_right hs' (sq_nonneg _))
  calc
    _ = (3:ℝ)^d * ((n:ℝ)^2 * δ * ((s:ℝ)^(d-2) * lowMass γ w)) := by ring
    _ ≤ (3:ℝ)^d * ((γ+1) * (s:ℝ)^2 * ((s:ℝ)^(d-2) * lowMass γ w)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (by positivity)) (by positivity)
    _ = (3:ℝ)^d * ((s:ℝ)^d * lowMass γ w) * (γ+1) := by
      have h : (s:ℝ)^2 * (s:ℝ)^(d-2) = (s:ℝ)^d := by
        rw [← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ d)]
      rw [← h]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
      (by positivity)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
