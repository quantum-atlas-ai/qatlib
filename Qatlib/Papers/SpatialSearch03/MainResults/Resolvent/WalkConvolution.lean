/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WalkPack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Cauchy products at a fixed truncation degree

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- The convolution coefficients of the dth power of a formal series. -/
def walkConvolution (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | d+1, k => ∑ j ∈ range (k+1), f j * walkConvolution f d (k-j)

/-- Reindex the triangular convolution as a sum over truncated rows. -/
theorem walkConvolution_pack (f : ℕ → ℕ) (d b r : ℕ) :
    walkPack b r (walkConvolution f (d+1)) =
      ∑ j ∈ range r, (f j * b^j) * walkPack b (r-j) (walkConvolution f d) := by
  let F (j k : ℕ) := f j * b^j * (walkConvolution f d k * b^k)
  rw [walkPack]
  calc
    _ = ∑ m ∈ range r, ∑ j ∈ range (m+1), F j (m-j) := by
      refine sum_congr rfl fun m _ => ?_
      rw [walkConvolution,sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have he : b^m = b^j * b^(m-j) := by
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
      rw [he]
      unfold F
      ring
    _ = _ := by
      rw [sum_range_diag_flip]
      simp only [F,walkPack,mul_sum]

/-- Powers preserve the polynomial prefix up to the designated modulus. -/
theorem walkConvolution_prefix (f : ℕ → ℕ) (d b m : ℕ) (hr : r ≤ m) :
    walkPack b m f ^ d ≡ walkPack b r (walkConvolution f d) [MOD b^r] := by
  induction d generalizing r with
  | zero =>
    cases r with
    | zero => simp [Nat.ModEq,walkPack]
    | succ r =>
      simp [walkPack,walkConvolution,sum_ite_eq',Nat.ModEq]
  | succ d ih =>
    rw [pow_succ',walkConvolution_pack]
    refine ((walkPack_prefix (b:=b) hr f).mul_right (walkPack b m f ^ d)).trans ?_
    rw [walkPack,sum_mul]
    refine walkPack_sum r fun j hj => ?_
    have hh := (ih (show r-j ≤ m by omega)).mul_left' (b^j)
    rw [← pow_add,Nat.add_sub_of_le hj.le] at hh
    rw [mul_assoc,mul_assoc]
    exact hh.mul_left _

/-- The base can be chosen uniformly from the degree limit and a bound
on each input coefficient. -/
theorem walkConvolution_bound {f : ℕ → ℕ} {C m : ℕ}
    (hf : ∀ j ≤ m, f j ≤ C) (d k : ℕ) (hk : k ≤ m) :
    walkConvolution f d k ≤ ((m+1)*C)^d := by
  induction d generalizing k with
  | zero => simp only [walkConvolution,pow_zero];split <;> omega
  | succ d ih =>
    rw [walkConvolution,pow_succ']
    calc
      _ ≤ ∑ _j ∈ range (k+1), C * ((m+1)*C)^d := by
        refine sum_le_sum fun j hj => ?_
        have := mem_range.mp hj
        exact Nat.mul_le_mul (hf j (by omega)) (ih _ (by omega))
      _ ≤ _ := by
        rw [sum_const,card_range,smul_eq_mul,← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C (by omega))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
