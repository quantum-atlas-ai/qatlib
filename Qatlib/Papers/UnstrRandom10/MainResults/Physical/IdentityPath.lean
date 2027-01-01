/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.SpinLevels
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TerminalGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Size-independent minimum on the identity path, page four

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


namespace ProductState

/-- For nonempty strings the first excitation costs exactly one spin splitting. -/
theorem identity_gap (n : ℕ) [NeZero n] (hs : 0 ≤ s) :
    gap (Equiv.refl (Bits n)) s = splitSize s := by
  rw [gap,first n hs,le_antisymm (next_ge n hs) (next_le n hs),add_sub_cancel_left]

/-- There is a unique minimizing point for the one-spin splitting. -/
theorem sharp (s : ℝ) : splitSize (1/2) ≤ splitSize s ∧
    (splitSize (1/2) = splitSize s ↔ s = 1/2) := by
  have e := split_sq s
  have f := split_sq (1/2)
  refine ⟨?_,?_⟩
  · nlinarith [sq_nonneg (s-1/2),split_pos s,split_pos (1/2)]
  constructor
  · intro h
    rw [h] at f
    nlinarith [sq_nonneg (s-1/2)]
  · rintro rfl
    rfl

/-- The minimum in the Figure 2 discussion is independent of the word length. -/
theorem identity_min (n : ℕ) [NeZero n] :
    minGap (Equiv.refl (Bits n)) = 1/Real.sqrt 2 := by
  obtain ⟨s,hs,e,h⟩ := minGap_attained (Equiv.refl (Bits n))
  have hm := h (1/2) (by constructor <;> norm_num)
  rw [identity_gap n hs.1,identity_gap n (by norm_num)] at hm
  rw [e,identity_gap n hs.1,le_antisymm hm (sharp s).1,splitSize]
  rw [show (1-(1/2:ℝ))^2+(1/2:ℝ)^2 = 1/2 by norm_num,Real.sqrt_div (by norm_num),
    Real.sqrt_one]

/-- Equality of the actual matrices preserves the separation of the first two levels. -/
theorem gap_ext (π σ : Equiv.Perm (Bits n)) (he : model π s = model σ t) :
    gap π s = gap σ t := by
  have hg {A B : Matrix (Bits n) (Bits n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      (h : A = B) : second hA - low hA = second hB - low hB := by subst B; rfl
  exact hg (field_hermitian _ _) (field_hermitian _ _) he

/-- The initial gap does not depend on the stored permutation. -/
theorem initial_gap [NeZero n] (π : Equiv.Perm (Bits n)) : gap π 0 = 1 := by
  have he : model π 0 = model (Equiv.refl (Bits n)) 0 := by simp [model,field]
  rw [gap_ext π _ he,identity_gap n le_rfl]
  norm_num [splitSize]

end ProductState

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
