/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.CopyRegisters

@[expose] public section

/-!
# Extending prefix effects between copy budgets

An event on a shorter prefix can be tested on the complete input by
discarding the unused suffix. This file proves consistency under growth
by one copy and reflects positivity back to the original prefix.

## Main statements

* `pad_succ` identifies two consecutive extensions with a single extension.
* `reflect_positive` recovers positivity by fixing a basis suffix.
* `carry` and `due` distinguish an event seen by a given time
  from an event occurring exactly then.

See [Watrous2018] for measurement on composite inputs.

## References

* [Watrous, 2018][Watrous2018]
-/

noncomputable section
open Matrix
open scoped Classical Matrix Kronecker ComplexOrder
open Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
namespace Qatlib.Concepts.ProgramKit.CopyPOVM

/-- Matrices on exactly q ordinary copies of the unknown input. -/
abbrev Block (I : Type*) (q : ℕ) := Matrix (Copies I q) (Copies I q) ℂ

variable {I : Type*} [Fintype I] [DecidableEq I] {k q : ℕ}

private theorem pad_entry (r : ℕ) (E : Block I k) (x y : Copies I (k+r)) :
    pad k r E x y =
      if ∀ j : Fin r, x (Fin.natAdd k j) = y (Fin.natAdd k j) then
        E (fun i => x (i.castAdd r)) (fun i => y (i.castAdd r)) else 0 := by
  rw [pad, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  change E (fun i => x (i.castAdd r)) (fun i => y (i.castAdd r)) *
    (if (fun j : Fin r => x (Fin.natAdd k j)) = (fun j => y (Fin.natAdd k j))
      then 1 else 0) = _
  simp only [funext_iff, mul_ite, mul_one, mul_zero]

/-- Appending zero unused registers leaves the matrix unchanged. -/
theorem pad_none (E : Block I k) : pad k 0 E = E := by
  ext i j
  rw [pad_entry, ite_eq_left (by intro p; exact Fin.elim0 p)]
  rfl

/-- Padding a previously padded effect by one copy amounts to
discarding the entire unused suffix together. -/
theorem pad_succ (E : Block I k) (r : ℕ) :
    pad (k+r) 1 (pad k r E) = pad k (r+1) E := by
  ext x y
  have h : (∀ i : Fin (r+1), x (Fin.natAdd k i) = y (Fin.natAdd k i)) ↔
      (∀ j : Fin 1, x (Fin.natAdd (k+r) j) = y (Fin.natAdd (k+r) j)) ∧
      ∀ i : Fin r, x ((Fin.natAdd k i).castAdd 1) = y ((Fin.natAdd k i).castAdd 1) := by
    constructor
    · intro ha
      refine ⟨fun j => ?_, fun i => ha i.castSucc⟩
      rw [Subsingleton.elim j 0]
      exact ha (Fin.last r)
    rintro ⟨hl,hi⟩ i
    cases i using Fin.lastCases with
    | last => exact hl 0
    | cast j => exact hi j
  simp only [pad_entry, h, ite_and]
  rfl

/-- Adding identity factors commutes with a finite sum of effects. -/
theorem pad_sum {X : Type*} [Fintype X] (E : X → Block I k) (r : ℕ) :
    pad k r (∑ x, E x) = ∑ x, pad k r (E x) := by
  ext i j
  simp only [Matrix.sum_apply, pad_entry]
  split <;> simp

/-- Restrict a positive padded effect to any fixed suffix. This
requires a nonempty physical index. -/
theorem reflect_positive [Nonempty I] (E : Block I k)
    (h : (pad k 1 E).PosSemidef) : E.PosSemidef := by
  let j := Classical.choice (inferInstance : Nonempty I)
  let e := fun x => (splitCopies I k 1).symm (x,fun _ => j)
  have he : (pad k 1 E).submatrix e e = E := by
    ext x y
    simp [pad, e, Matrix.kroneckerMap_apply]
  exact he ▸ h.submatrix e

/-- Release a matrix only at its own stopping time. -/
def due (E : Block I k) (q : ℕ) : Block I q :=
  if h : k = q then h ▸ E else 0

/-- Release an effect when its stopping time is reached. Each later
input is appended by the identity. -/
def carry (E : Block I k) : (q : ℕ) → Block I q
  | 0 => due E 0
  | q+1 => pad q 1 (carry E q) + due E (q+1)

omit [Fintype I] [DecidableEq I] in
/-- Release at the specified time is exact. -/
theorem due_self (E : Block I k) : due E k = E := by simp [due]

omit [Fintype I] [DecidableEq I] in
/-- Effects at all other times vanish. -/
theorem due_other (E : Block I k) (h : k ≠ q) : due E q = 0 := by simp [due, h]

theorem before (E : Block I k) (h : q < k) : carry E q = 0 := by
  induction q with
  | zero => rw [carry, due_other _ (by omega)]
  | succ q ih => rw [carry, ih (by omega), pad_zero, due_other _ (by omega), add_zero]

/-- No padding is applied right at the stopping time. -/
theorem carry_self (E : Block I k) : carry E k = E := by
  cases k with
  | zero => rw [carry, due_self]
  | succ k => rw [carry, before _ (by omega), pad_zero, due_self, zero_add]

/-- The accumulated effect is exactly the original input effect
padded by all unused copies, with no factor of the suffix dimension. -/
theorem carry_add (E : Block I k) (r : ℕ) : carry E (k+r) = pad k r E := by
  induction r with
  | zero => exact (carry_self E).trans (pad_none E).symm
  | succ r ih =>
    change carry E (k+r+1) = _
    rw [carry, due_other _ (by omega), add_zero, ih, pad_succ]

end Qatlib.Concepts.ProgramKit.CopyPOVM
