/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Integer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite quadratic test on every real combination of trial coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

namespace NumberData

variable {P Q : Digits} {A₀ B₀ E₀ : ℤ}

/-- A quadratic form on two inputs, expressed through its values on
the basis pair and their sum. -/
def combine (x y A B C : ℝ) := x^2*A+y^2*B+x*y*(C-A-B)

/-- Three integer signs give nonpositivity over the full real plane. -/
theorem combine_nonpos {a b c : ℝ} (ha : a ≤ 0) (hb : b ≤ 0)
    (hc : (c-a-b)^2 ≤ 4*a*b) (x y : ℝ) : combine x y a b c ≤ 0 := by
  have h₀ := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) ha)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hb)
  have hh : (x*y*(c-a-b))^2 ≤ (-(x^2*a+y^2*b))^2 := by
    linarith only [sq_nonneg (x^2*a-y^2*b),mul_le_mul_of_nonneg_left hc (sq_nonneg (x*y))]
  have ht := le_of_sq_le_sq hh (neg_nonneg.mpr h₀)
  rw [combine]
  linarith only [ht]

private theorem combine_sum (x y : ℝ) (a b c : ℕ → ℝ) (m : ℕ) :
    combine x y (∑ i ∈ range m, a i) (∑ i ∈ range m, b i) (∑ i ∈ range m, c i) =
      ∑ i ∈ range m, combine x y (a i) (b i) (c i) := by
  simp only [combine,mul_sum,← sum_add_distrib,← sum_sub_distrib]

private theorem combine_split (x y x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ) :
    combine x y (x₁+x₂+x₃) (y₁+y₂+y₃) (z₁+z₂+z₃) =
      combine x y x₁ y₁ z₁+combine x y x₂ y₂ z₂+combine x y x₃ y₃ z₃ := by
  unfold combine
  ring

/-- Exact polarization of the integer-coordinate score. -/
theorem Digits.combine (P : Digits) (E : ℤ) (m p k : ℕ) (x y : ℝ) (f g : ℕ → ℝ) :
    P.score E m p k (x • f+y • g) =
      NumberData.combine x y (P.score E m p k f) (P.score E m p k g) (P.score E m p k (f+g)) := by
  simp only [score,combine_split,combine_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun i _ => ?_
    simp only [NumberData.combine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · refine sum_congr rfl fun i _ => ?_
    simp only [NumberData.combine,left,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine sum_congr rfl fun i _ => ?_
  simp only [NumberData.combine,right,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
