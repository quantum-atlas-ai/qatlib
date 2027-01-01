/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AnnularSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A local summability estimate uniform in all dimensions greater than two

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


variable {r R : ℕ} {S : Finset (V n d)}

/-- Summing over any nonzero modes in a box of radius R costs O(n² R^(d−2)). -/
theorem infrared [NeZero d] (hd : 3 ≤ d) (hR : 1 ≤ R)
    (h : ∀ m ∈ S, 1 ≤ maxNorm n m ∧ maxNorm n m ≤ R) :
    (∑ m ∈ S, (energy m)⁻¹) ≤ 3^d * (n : ℝ)^2 * (R : ℝ)^(d-2) := by
  have he : ∀ s ∈ Icc 1 R, 3 * 3^d * ((s:ℝ)^d / (s:ℝ)^3) ≤
      3 * 3^d * (R : ℝ)^(d-3) := by
    intro s hs
    have hp : (0 : ℝ) < s := Nat.cast_pos.mpr (mem_Icc.mp hs).1
    rw [div_eq_mul_inv,← pow_sub₀ _ hp.ne' hd]
    gcongr
    exact (mem_Icc.mp hs).2
  have hsum := sum_le_sum he
  rw [sum_const,Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul] at hsum
  have hu := boundary_layer (by omega : 2 ≤ d) hR (S := S) (fun m hm => (h m hm).2)
  apply (restricted_sum (le_refl 1) h).trans
  refine (mul_le_mul_of_nonneg_left (add_le_add hsum hu) (by positivity)).trans ?_
  have hx : (R:ℝ)^(d-2) = (R:ℝ)^(d-3)*R := by
    rw [← pow_succ,show d-3+1 = d-2 by omega]
  rw [hx]
  linarith [show 0 ≤ (3:ℝ)^d * (n:ℝ)^2 * ((R:ℝ)^(d-3)*R) by positivity]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
