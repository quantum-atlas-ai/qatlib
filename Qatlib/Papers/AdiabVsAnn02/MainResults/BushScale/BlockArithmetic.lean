/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Determinants and strict scalar pivot signs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

namespace BlockTest

variable {C : BlockTest n}

/-- A successful run has also verified every prefix. -/
theorem prefix_ok (h : C.Accepted) {i : ℕ} (hi : i ≤ n+1) : (C.run i).ok = true := by
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ i _ ih =>
    rw [run,advance] at ih
    exact (Bool.and_eq_true _ _).mp ih |>.1

/-- The two strict sign conditions hold in every physical layer. -/
theorem signs (h : C.Accepted) (i : Fin (n+1)) :
    sign (C.run i).x (C.run i).q (C.negative (2*i.val)) = true ∧
    sign (C.run i).d (C.run i).x (C.negative (2*i.val+1)) = true := by
  have hp := prefix_ok h (show i.val+1 ≤ n+1 from i.isLt)
  rw [run,advance] at hp
  exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hp).2

/-- The update for the next denominator is exact. Its three-term
formula avoids division even at very large integer precision. -/
theorem determinant (C : BlockTest n) (i : ℕ) :
    (C.run i).x*(C.run i).z-(C.run i).y^2 = (C.run i).q*(C.run i).d := by
  induction i with
  | zero => simp only [run];ring
  | succ i ih =>
    rw [run,advance]
    dsimp only
    linear_combination (C.link i)^2 * ih

end BlockTest

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
