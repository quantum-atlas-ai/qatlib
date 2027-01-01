/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Word.Physical

@[expose] public section

/-!
# Division-free residuals and the means in Appendix A of [BihamEtAl2001]
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Component

open Qatlib.Foundations.PureStateMath
open Finset

variable {I : Type} [Fintype I]

/-- Total probability of a component, before or after normalization of the reference. -/
def mass (a : QState I) : ℝ := ∑ i, ‖a i‖^2

/-- The numerator of (A1) or (A5) on one part of the partition. -/
def overlap (η a : QState I) : ℂ := ∑ i, star (η i) * a i

/-- The weighted average, defined as zero on a component of zero weight. -/
def mean (η a : QState I) : ℂ := overlap η a / (mass η : ℂ)

/-- The individual residual avoids any division by an entry of the reference. -/
def residual (η a : QState I) : QState I := fun i => a i - η i * mean η a

/-- Component probabilities are nonnegative. -/
theorem nonneg (a : QState I) : 0 ≤ mass a := by
  exact sum_nonneg fun i _ => sq_nonneg ‖a i‖

/-- Vanishing reference weight forces all its coordinates to vanish. -/
theorem zero {η : QState I} (h : mass η = 0) (i : I) : η i = 0 := by
  have hs := single_le_sum (s := univ) (f := fun i => ‖η i‖^2)
    (fun i _ => sq_nonneg _) (mem_univ i)
  have he := le_antisymm (hs.trans (le_of_eq h)) (sq_nonneg _)
  simpa using he

/-- The source sums divide by the total weight rather than individual entries.
The numerator is recovered even when the total weight is zero. -/
theorem recover (η a : QState I) : (mass η : ℂ) * mean η a = overlap η a := by
  by_cases h : mass η = 0
  · simp [overlap, h, zero h]
  rw [mean, mul_div_cancel₀ _ (by exact_mod_cast h : (mass η : ℂ) ≠ 0)]

/-- The overlap of a component with itself is its total probability. -/
theorem self (a : QState I) : overlap a a = (mass a : ℂ) := by
  simp only [mass, overlap, Complex.ofReal_sum, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  rfl

/-- Interchanging arguments conjugates the overlap. -/
theorem swap (η a : QState I) : star (overlap η a) = overlap a η := by
  simp only [overlap, star_sum, star_mul, star_star]

/-- The component update consists of a common drive and a signed phase. -/
def advance (η a : QState I) (c z : ℂ) : QState I := fun i => η i * c - z * a i

/-- Taking a reference overlap commutes with the affine component update. -/
theorem affine (x η a : QState I) (c z : ℂ) :
    overlap x (advance η a c z) = overlap x η * c - z * overlap x a := by
  unfold overlap advance
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

end Qatlib.Papers.RecurGrover00.MainResults.Component
