/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Balance
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A connected set of links through the off branch

Use the off branch as a chain, then one root edge to each remaining
vertex. This set of links will suffice for a lower gap bound. All
comparisons use the actual matrix entries of Eq. (49).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

/-- Every vertex along the off branch has the same diagonal entry. -/
theorem off_diag (d s : ℝ) (i : Fin (n+1)) :
    bushHLam n d s (1,i) (1,i) = drive s * (strength n d + n) + s := by
  simp [bushHLam,bushH0Lam,bushHP,bushBitA,bushB,spinSx,bushCost,drive,strength]
  ring

/-- Signs away from the diagonal for any nonnegative root multiplier. -/
theorem off_sign (n : ℕ) (hd : 0 ≤ d) (hs : s ≤ 1) : OffNonpos (bushHLam n d s) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hp := sub_nonneg.mpr hs
  by_cases ha : a = b
  · subst b
    have hi : i ≠ j := fun e => h (by rw [e])
    simp only [bushHLam,bushHP,bushH0Lam,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      diagonal_apply_ne _ h,ite_eq_right hi,ite_true,mul_zero,zero_add,one_mul,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hp (driver_off n i j hi)
  by_cases hi : i = j
  · simp only [bushHLam,bushHP,bushH0Lam,bushBitA,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,diagonal_apply_ne _ h,ite_eq_right ha,ite_eq_left hi,mul_one,
      zero_mul,add_zero,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hp
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num))
  · simp [bushHLam,bushH0Lam,bushHP,ha,hi]

/-- Magnitude of a leaf coupling on the off branch. -/
theorem leaf_entry (d s : ℝ) (i : Fin n) :
    -(bushHLam n d s (1,i.castSucc) (1,i.succ)) = drive s * edge n i.val := by
  have h : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [bushHLam,bushHP,bushH0Lam,h,bushB,spinSx,drive,edge]
  ring

/-- Magnitude of the root coupling at every leaf weight. -/
theorem root_entry (d s : ℝ) (i : Fin (n+1)) :
    -(bushHLam n d s (1,i) (0,i)) = drive s * strength n d := by
  simp [bushHLam,bushHP,bushH0Lam,bushBitA,drive,strength]
  ring

/-- Each leaf link in the chosen chain is strict before the final point. -/
theorem leaf_negative (d : ℝ) (hs : s < 1) (i : Fin n) :
    bushHLam n d s (1,i.castSucc) (1,i.succ) < 0 := by
  rw [← neg_pos,leaf_entry]
  exact mul_pos (half_pos (sub_pos.mpr hs)) (zero_lt_one.trans_le (edge_range i.isLt).1)

/-- Every root link is strict throughout the open part of the path. -/
theorem root_negative (hd : 0 < d) (hs : s < 1) (i : Fin (n+1)) :
    bushHLam n d s (1,i) (0,i) < 0 := by
  rw [← neg_pos,root_entry]
  exact mul_pos (half_pos (sub_pos.mpr hs)) (by unfold strength; positivity)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
