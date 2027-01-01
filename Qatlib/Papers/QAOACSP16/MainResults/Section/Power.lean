/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second and fourth moment decompositions on the sign cube
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Bonami

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.FamilySupport
open TypicalQaoa.QaoaState

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A raw moment under the uniform cube law. -/
def moment (f : (V → Bool) → ℝ) (d : ℕ) := uniformExpect fun x => f x ^ d

/-- The second moment is nonnegative. -/
theorem second_nonneg (f : (V → Bool) → ℝ) : 0 ≤ moment f 2 := by
  unfold moment uniformExpect
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- The fourth moment is nonnegative. -/
theorem fourth_nonneg (f : (V → Bool) → ℝ) : 0 ≤ moment f 4 := by
  unfold moment uniformExpect
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)

/-- Cauchy-Schwarz with the uniform normalization on both sides. -/
theorem cauchy (f g : (V → Bool) → ℝ) :
    (uniformExpect fun x => f x * g x)^2 ≤ moment f 2 * moment g 2 := by
  simp only [moment,uniformExpect,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)

variable (j : V) (f : (V → Bool) → ℝ)

/-- Averaging over one distinguished coordinate preserves the mean. -/
theorem preserve : uniformExpect (evenPart j f) = uniformExpect f := by
  simp only [evenPart,uniformExpect,← Finset.sum_div,Finset.sum_add_distrib,sum_flipAt]
  ring

/-- Orthogonal second-moment splitting. -/
theorem two :
    moment f 2 = moment (evenPart j f) 2 + moment (oddPart j f) 2 := by
  unfold moment
  rw [← preserve j (fun x => f x ^ 2),← uniformExpect_add]
  refine congrArg uniformExpect (funext fun x => ?_)
  rw [odd_value]
  unfold evenPart
  rcases charFun_eq_one_or_neg_one {j} x with h|h <;> rw [h] <;> ring

/-- Coefficient 6 of the even mixed term in the fourth moment. -/
theorem four :
    moment f 4 = moment (evenPart j f) 4 +
      6 * uniformExpect (fun x => evenPart j f x ^ 2 * oddPart j f x ^ 2) +
      moment (oddPart j f) 4 := by
  unfold moment
  rw [← preserve j (fun x => f x ^ 4),← uniformExpect_smul,← uniformExpect_add,
    ← uniformExpect_add]
  refine congrArg uniformExpect (funext fun x => ?_)
  rw [odd_value]
  unfold evenPart
  rcases charFun_eq_one_or_neg_one {j} x with h|h <;> rw [h] <;> ring

end Qatlib.Papers.QAOACSP16.MainResults.Bonami
