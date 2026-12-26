/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.CopyPOVM
public import Qatlib.Concepts.Execution.Programs.QPrograms.StoppingReadout

@[expose] public section

/-!
# Measuring a variable number of fresh copies

The first measurement determines both the size of the remaining
input block and the output type of the second measurement. Every
branch retains its exact copy count, including early exits that use
no further copies. No distribution on the first outcomes is assumed.

## Main statements

* `adaptive` constructs the effects of a two-stage stopping measurement.
* `weight_adaptive` identifies the operational weight of every transcript.
* `adaptive_used` exposes the exact charge before padding to a common budget.

The measurement calculus follows [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

noncomputable section
open Matrix
open scoped Classical Matrix Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
open Qatlib.Concepts.ProgramKit.Effects
namespace Qatlib.Concepts.ProgramKit.CopyPOVM

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] {k Q : ℕ}

/-- Summing all second outcomes leaves the first effect, padded by
the identity on the additional input block. -/
theorem marginal {Z : Type*} [Fintype Z] {j : ℕ} (P : POVM X (Copies I k))
    (x : X) (R : POVM Z (Copies I j)) :
    ∑ z, effect (follow P (fun _ => R)) (x, z) = pad k j (effect P x) := by
  let e := splitCopies I k j
  change ∑ z, (effect P x ⊗ₖ effect R z).submatrix e e = _
  have h : (∑ z, (effect P x ⊗ₖ effect R z).submatrix e e) =
      (∑ z, effect P x ⊗ₖ effect R z).submatrix e e := by
    ext i l
    simp [Matrix.sum_apply]
  rw [h, sum_right, total]
  rfl

/-- If the sum of a family equals a padded parent, the same equality
holds at every later budget. -/
theorem marginal_carry {Z : Type*} [Fintype Z] {j : ℕ} (E : Z → Block I (k+j))
    (A : Block I k) (he : ∑ z, E z = pad k j A) (hq : k+j ≤ Q) :
    ∑ z, carry (E z) Q = carry A Q := by
  induction Q, hq using Nat.le_induction with
  | base => simp only [carry_self, he, carry_add]
  | succ q h ih =>
    have ha : k ≠ q+1 := by omega
    have hb : k+j ≠ q+1 := by omega
    simp only [carry, due_other _ ha, due_other _ hb, add_zero, ← pad_sum, ih]

/-- Complete a first-stage observation to any larger input size. -/
theorem carry_total (P : POVM X (Copies I k)) (hq : k ≤ Q) :
    ∑ x, carry (effect P x) Q = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [carry_add, ← pad_sum, total, pad_one]

/-- A measurement with a fixed stopping time is a special case.
It releases no output earlier than the specified number of copies. -/
def fixed (P : POVM X (Copies I k)) : StoppingPOVM I X k where
  used _ := k
  bound _ := le_rfl
  effect := effect P
  positive := positive P
  complete := by simp only [carry_self, total]

/-- The stopping weight of a fixed readout is its original Born weight. -/
theorem weight_fixed (P : POVM X (Copies I k)) (v : QState I) (x : X) :
    (fixed P).weight v x = weight P (copies v k) x := rfl

variable {Y : X → Type*} [∀ x, Fintype (Y x)] (P : POVM X (Copies I k))
    (r : X → ℕ) (R : (x : X) → POVM (Y x) (Copies I (r x)))
    (base : k ≤ Q) (bound : ∀ x, k+r x ≤ Q)

/-- Branch on an observed value, measuring a block of the indicated
size on that branch. The maximum budget is only used for completeness. -/
def adaptive : StoppingPOVM I ((x : X) × Y x) Q where
  used t := k + r t.1
  bound t := bound t.1
  effect t := effect (follow P (fun _ => R t.1)) (t.1, t.2)
  positive t := positive (follow P (fun _ => R t.1)) (t.1, t.2)
  complete := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (carry_total P base)
    apply Finset.sum_congr rfl
    intro x _
    exact marginal_carry _ _ (marginal P x (R x)) (bound x)

/-- Every outcome is charged for exactly its two input blocks. -/
theorem adaptive_used (x : X) (y : Y x) :
    (adaptive P r R base bound).used ⟨x,y⟩ = k+r x := rfl

/-- Joint weight on independent copies of the same unknown state. -/
theorem weight_adaptive (v : QState I) (x : X) (y : Y x) :
    (adaptive P r R base bound).weight v ⟨x,y⟩ =
      weight P (copies v k) x * weight (R x) (copies v (r x)) y :=
  weight_follow P (fun _ => R x) v x y

end Qatlib.Concepts.ProgramKit.CopyPOVM
