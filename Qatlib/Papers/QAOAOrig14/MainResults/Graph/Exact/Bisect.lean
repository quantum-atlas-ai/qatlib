/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Rational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Certified rational access to one exact coordinate
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

/-- Read a dyadic interval by comparing rational midpoints to the
same preferred coordinate at every step. -/
def bisect (r : Record ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,1)
  | k+1 =>
    let a := bisect r k
    let c := (a.1+a.2)/2
    if compareAt r c then (a.1,c) else (c,a.2)

/-- A correct comparison record yields a certified rational
interval of width 2^(-k) after k comparisons. -/
theorem bisect_correct {r : Record ℚ} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ z ∈ Set.Icc (0:ℚ) 1, compareAt r z = true ↔ x ≤ (z:ℝ)) (k : ℕ) :
    let a := bisect r k
    0 ≤ a.1 ∧ a.2 ≤ 1 ∧ (a.1:ℝ) ≤ x ∧ x ≤ (a.2:ℝ) ∧
      a.2-a.1 = (1/2:ℚ)^k := by
  induction k with
  | zero =>
    simpa only [bisect,Rat.cast_zero,Rat.cast_one,pow_zero,sub_zero,
      le_refl,true_and,and_true,Set.mem_Icc] using hx
  | succ k ih =>
    let a := bisect r k
    let c := (a.1+a.2)/2
    obtain ⟨hl,hu,hlx,hxu,hk⟩ := ih
    have hlr : a.1 ≤ a.2 := by exact_mod_cast hlx.trans hxu
    have hmid : c ∈ Set.Icc (0:ℚ) 1 := by
      change 0 ≤ a.1 at hl
      change a.2 ≤ 1 at hu
      unfold c
      constructor <;> linarith
    change a.2-a.1 = (1/2:ℚ)^k at hk
    rw [bisect]
    change let b := if compareAt r c then (a.1,c) else (c,a.2)
           0 ≤ b.1 ∧ b.2 ≤ 1 ∧ (b.1:ℝ) ≤ x ∧ x ≤ (b.2:ℝ) ∧
             b.2-b.1 = (1/2:ℚ)^(k+1)
    by_cases he : compareAt r c = true
    · simp only [ite_eq_left he]
      refine ⟨hl,hmid.2,hlx,(hc c hmid).mp he,?_⟩
      rw [pow_succ,← hk]
      unfold c
      ring
    simp only [ite_eq_right he]
    have hh := (lt_of_not_ge (fun e => he ((hc c hmid).mpr e))).le
    refine ⟨hmid.1,hu,hh,hxu,?_⟩
    rw [pow_succ,← hk]
    unfold c
    ring

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
