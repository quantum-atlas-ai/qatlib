/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMajor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reciprocal-size consistency of the finite position operators

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- Uniform link comparison between any two finite lengths. -/
theorem link_change (hn : n ≤ m) (hx : 0 ≤ x) (hi : x ≤ mark i) :
    N n* |bond m x-bond n x| ≤ mark i^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (bond_mono hx hn))]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub (bond_le hx m) le_rfl) (size_pos n).le).trans ?_
  refine (bond_rate hx n).trans ?_
  have hh : √x ≤ mark i := by
    apply sqrt_le_iff.mpr
    exact ⟨(mark_pos i).le,hi.trans (by
      rw [sq]
      exact le_mul_of_one_le_right (mark_pos i).le (mark_ge i))⟩
  rw [sq]
  exact mul_le_mul hh hi hx (mark_pos i).le

/-- An entrywise difference bound, with each finite boundary represented explicitly. -/
theorem link_step (hn : n ≤ m) (i : ℕ) (f : ℕ → ℝ) :
    N n* |positionOp m f i-positionOp n f i| ≤
      mark i^2* |f (i-1)|+mark i^2* |f (i+1)| := by
  have ht : positionOp m f i-positionOp n f i =
      -width*((bond m i-bond n i)*f (i-1)+(bond m (mark i)-bond n (mark i))*f (i+1)) := by
    rw [position_row,position_row];ring
  rw [ht,abs_mul,abs_neg,abs_of_pos width_pos]
  have hw : width ≤ 1 := by norm_num [width]
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hw).trans
    (abs_add_le _ _)) (size_pos n).le).trans ?_
  rw [abs_mul,abs_mul,mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (link_change hn (Nat.cast_nonneg i) (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (link_change hn (mark_pos i).le le_rfl) (abs_nonneg _))

/-- A reciprocal-length error envelope after a single position multiplication. -/
def linkBound (A : ℕ → ℝ) (k : ℕ) := 2*(5^(k+2)*A (k+2))

/-- Two powers of the occupation suffice for a full reciprocal-length estimate. -/
theorem Major.rate (h : Major A f) (hn : n ≤ m) :
    Major (linkBound A) (N n • (positionOp m f-positionOp n f)) := by
  intro k i
  rw [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul,abs_of_pos (size_pos n)]
  refine (mul_le_mul_of_nonneg_left (link_step hn i f) (pow_pos (mark_pos i) k).le).trans ?_
  rw [mul_add,← mul_assoc,← mul_assoc,← pow_add,linkBound,two_mul]
  exact add_le_add (h.near _ ⟨by omega,by omega⟩) (h.near _ ⟨by omega,by omega⟩)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
