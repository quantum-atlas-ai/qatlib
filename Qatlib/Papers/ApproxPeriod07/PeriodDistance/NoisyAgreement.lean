/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Disagreement with a shorter periodic pattern

[ShparlinskiWinterhof2007], Theorem 3, proof on p. 213, compares the
consistent noisy readout with a candidate of shorter period. Two
agreement tests lose at most twice the Hamming disagreement count.
Where both tests pass, the exact signal changes by at most twice the
readout radius. The autocorrelation and period-finding bounds are
separate inputs to this argument.

* [Journal article](https://doi.org/10.1016/j.ipl.2007.02.019)
-/

namespace Qatlib.Papers.ApproxPeriod07

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- The disagreement positions of the sampled and candidate sequences on one full window. -/
def disagreements (observed candidate : A → B) : Finset A :=
  Finset.univ.filter fun x => observed x ≠ candidate x

/-- At least the window size minus twice the Hamming distance passes both tests.
Addition avoids truncating a natural-number subtraction. -/
theorem card_le_double_disagreements_add_agreement (observed candidate : A → B)
    (shift : A ≃ A) :
    Fintype.card A ≤ 2 * (disagreements observed candidate).card +
      (Finset.univ.filter fun x =>
        observed x = candidate x ∧ observed (shift x) = candidate (shift x)).card := by
  let bad := disagreements observed candidate
  let shiftedBad := disagreements (observed ∘ shift) (candidate ∘ shift)
  have himage : shiftedBad.image shift = bad := by
    ext y
    simp only [shiftedBad, bad, disagreements, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨shift.symm y, by simpa, shift.apply_symm_apply y⟩
  have hcards : shiftedBad.card = bad.card := by
    rw [← himage, Finset.card_image_of_injective _ shift.injective]
  have hcomp : (Finset.univ.filter fun x =>
        observed x = candidate x ∧ observed (shift x) = candidate (shift x)) =
      Finset.univ \ (bad ∪ shiftedBad) := by
    ext x
    simp [bad, shiftedBad, disagreements]
  rw [hcomp]
  have hsum := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (bad ∪ shiftedBad))
  have hbound := Finset.card_union_le bad shiftedBad
  rw [hcards] at hbound
  have htotal : (Finset.univ : Finset A).card = Fintype.card A := Finset.card_univ
  change Fintype.card A ≤ 2 * bad.card + (Finset.univ \ (bad ∪ shiftedBad)).card
  omega

/-- When both reads agree with a shift-invariant candidate, the original
representatives differ by at most twice the pointwise radius. -/
theorem signal_difference_le_of_double_agreement {X : Type*}
    (signal observed candidate : X → ℝ) (shift : X → X) (radius : ℝ)
    (hnoise : ∀ x, |signal x - observed x| ≤ radius)
    (hperiod : ∀ x, candidate (shift x) = candidate x)
    (x : X) (hx : observed x = candidate x)
    (hx' : observed (shift x) = candidate (shift x)) :
    |signal x - signal (shift x)| ≤ 2 * radius := by
  have hsame : observed x = observed (shift x) := by rw [hx, hx', hperiod]
  have h₁ := hnoise x
  have h₂ := hnoise (shift x)
  rw [← hsame, abs_sub_comm] at h₂
  linarith [abs_sub_le (signal x) (observed x) (signal (shift x))]

end Qatlib.Papers.ApproxPeriod07
