/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Mul
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite triangle inequality for normalized even moments
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

variable {l : ℕ}

variable {α : Type} [Fintype α] {X Y : ℝ} {f g : α → ℝ}

private theorem unit (hx : 0 < X) (hf : (𝔼 i, (f i)^l) ≤ X^l) :
    (𝔼 i, (f i / X)^l) ≤ 1 := by
  simp_rw [div_pow,← Finset.expect_div]
  exact (div_le_one (by positivity)).mpr hf

private theorem positive (hx : 0 < X) (hy : 0 < Y)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hx' : (𝔼 i, (f i)^l) ≤ X^l) (hy' : (𝔼 i, (g i)^l) ≤ Y^l) :
    (𝔼 i, (f i + g i)^l) ≤ (X+Y)^l := by
  let a := X/(X+Y)
  let b := Y/(X+Y)
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : 0 ≤ b := by unfold b;positivity
  have hab : a + b = 1 := by unfold a b;rw [← add_div,div_self (by positivity)]
  have pointwise (i : α) :
      ((f i + g i)/(X+Y))^l ≤ a*(f i / X)^l + b*(g i / Y)^l := by
    have h := (convexOn_pow (𝕜 := ℝ) l).2
      (show f i / X ∈ Set.Ici (0:ℝ) from div_nonneg (hf i) hx.le)
      (show g i / Y ∈ Set.Ici (0:ℝ) from div_nonneg (hg i) hy.le) ha hb hab
    simp only [smul_eq_mul] at h
    rw [show (f i + g i)/(X+Y) = a*(f i / X)+b*(g i / Y) by
        unfold a b;field_simp]
    exact h
  apply (div_le_one (by positivity : 0 < (X+Y)^l)).mp
  rw [Finset.expect_div]
  simp_rw [← div_pow]
  refine (Finset.expect_le_expect (fun i _ => pointwise i)).trans ?_
  rw [Finset.expect_add_distrib,← Finset.mul_expect,← Finset.mul_expect]
  exact (add_le_add (mul_le_of_le_one_right ha (unit hx hx'))
    (mul_le_of_le_one_right hb (unit hy hy'))).trans_eq hab

private theorem zero (hl : 0 < l) (hf : ∀ i, 0 ≤ f i)
    (h : (𝔼 i, (f i)^l) ≤ 0^l) : ∀ i, f i = 0 := by
  rw [zero_pow hl.ne'] at h
  have hp : ∀ i ∈ (Finset.univ : Finset α), 0 ≤ (f i)^l :=
    fun i _ => pow_nonneg (hf i) _
  have he := (Finset.expect_eq_zero_iff_of_nonneg hp).mp
    (le_antisymm h (Finset.expect_nonneg hp))
  exact fun i => eq_zero_of_pow_eq_zero (he i (Finset.mem_univ i))

/-- The moment of a sum is bounded using the two individual moment
bounds, with their scales added before taking the l-th power. -/
theorem triangle (hl : 0 < l) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hx' : (𝔼 i, (f i)^l) ≤ X^l) (hy' : (𝔼 i, (g i)^l) ≤ Y^l) :
    (𝔼 i, (f i + g i)^l) ≤ (X+Y)^l := by
  rcases hx.eq_or_lt with h|h
  · subst X
    simpa only [zero hl hf hx',zero_add] using hy'
  rcases hy.eq_or_lt with e|e
  · subst Y
    simpa only [zero hl hg hy',add_zero] using hx'
  exact positive h e hf hg hx' hy'

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
