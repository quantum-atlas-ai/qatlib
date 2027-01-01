/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Boxes
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A momentum width selected by the physical ground energy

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


/-- The ground-state depth never exceeds the cost of the single rank-one mark. -/
theorem depth_le_one {γ δ : ℝ} (hg : 0 < γ) (hd : 0 < δ)
    (hf : secular γ n d (-δ) = 1) : δ ≤ 1 := by
  have h := secular_le_inv (d := d) hg (NeZero.pos n) (neg_neg_of_pos hd)
  rw [hf,abs_neg,abs_of_pos hd,← one_div,le_div_iff₀ hd,one_mul] at h
  exact h

/-- Choose the smallest width reaching the energy scale. This handles both
sub-grid and macroscopic depths. -/
theorem width_exists {Γ δ : ℝ} (hΓ : 1 ≤ Γ) (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧ (n : ℝ)^2 * δ ≤ Γ * (r : ℝ)^2 ∧
      Γ * ((r-1 : ℕ) : ℝ)^2 < (n : ℝ)^2 * δ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h : ∃ r : ℕ, (n : ℝ)^2 * δ ≤ Γ * (r : ℝ)^2 :=
    ⟨n,by rw [mul_comm Γ];exact mul_le_mul_of_nonneg_left (hu.trans hΓ) (sq_nonneg _)⟩
  let r := Nat.find h
  have hr : (n : ℝ)^2 * δ ≤ Γ * (r : ℝ)^2 := Nat.find_spec h
  have hr0 : r ≠ 0 := by
    intro hz
    simp only [hz,Nat.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hr
    exact (not_lt_of_ge hr) (by positivity)
  refine ⟨r,Nat.one_le_iff_ne_zero.mpr hr0,Nat.find_min' h ?_,hr,?_⟩
  · rw [mul_comm Γ]
    exact mul_le_mul_of_nonneg_left (hu.trans hΓ) (sq_nonneg _)
  · exact lt_of_not_ge (Nat.find_min h (show r-1 < r from Nat.sub_lt (Nat.pos_of_ne_zero hr0) one_pos))

/-- Constant in the uniform low-dimensional amplitude bound. -/
def boxFactor (d : ℕ) : ℝ := 1 + 4 * Real.pi ^ 2 * d

theorem boxFactor_ge (d : ℕ) : 1 ≤ boxFactor d := by
  unfold boxFactor
  exact le_add_of_nonneg_right (by positivity)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
