/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Short
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Symmetric and antisymmetric increments on the two alternating grids
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Periods

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle
open Finset
variable {n t : ℕ} [NeZero n]

/-- An even query changes the vector by a skew component with zero center. -/
def skewChange (s : Fin n → ℝ) : Prop :=
  s 0 = 0 ∧ ∀ i : Fin n, i.val ≠ 0 → s i = -s (mirrorIndex i)

/-- Vanishing on the even query grid is equivalent to skew symmetry. -/
theorem even_iff (h : 2 ∣ t) (u v : Fin n → ℝ) :
    matchAt t u v ↔ skewChange (u-v) := by
  rw [match_iff]
  simp only [skewChange,Pi.sub_apply,sub_eq_zero,ite_eq_left h,neg_one_mul]

/-- An odd step changes the vector by a symmetric component with zero center. -/
theorem odd_iff (h : ¬2 ∣ t) (u v : Fin n → ℝ) :
    matchAt t u v ↔ u 0 = v 0 ∧ Circle.Symmetric (u-v) := by
  rw [match_iff]
  simp only [Circle.Symmetric,Pi.sub_apply,ite_eq_right h,one_mul]
  refine and_congr_right fun _ => ⟨?_,fun he i _ => he i⟩
  intro he i
  by_cases hi : i.val = 0
  · simp [mirrorIndex,hi]
  · exact he i hi

/-- Subtracting a skew increment preserves a match on the even grid. -/
theorem subtract (h : 2 ∣ t) {u v s : Fin n → ℝ} (hs : skewChange s)
    (hm : matchAt t u v) : matchAt t (u-s) v := by
  rw [even_iff h] at hm ⊢
  simp only [skewChange,Pi.sub_apply] at hm hs ⊢
  refine ⟨by linarith [hm.1,hs.1],?_⟩
  intro i hi
  linarith [hm.2 i hi,hs.2 i hi]

/-- Adding a skew increment preserves a match on the even grid. -/
theorem add (h : 2 ∣ t) {u v s : Fin n → ℝ} (hs : skewChange s)
    (hm : matchAt t u v) : matchAt t (u+s) v := by
  rw [even_iff h] at hm ⊢
  simp only [skewChange,Pi.sub_apply,Pi.add_apply] at hm hs ⊢
  refine ⟨by linarith [hm.1,hs.1],?_⟩
  intro i hi
  linarith [hm.2 i hi,hs.2 i hi]

end Qatlib.Papers.OrderedSearch06.MainResults.Periods
