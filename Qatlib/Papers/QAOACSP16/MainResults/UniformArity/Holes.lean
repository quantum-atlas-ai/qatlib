/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Randomly translated exceptional rows of a Boolean table

The positive literal is overridden at one auxiliary input. The
negative literal is overridden at three distinct auxiliary inputs.
Translation by a fresh uniform word gives a common probability at
every fixed assignment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open TypicalQaoa.QaoaState Greedy

/-- Number of exceptional rows. -/
def count (p : Bool) : ℝ := if p then 1 else 3

variable {V : Type} [DecidableEq V] (S : Finset V) (a b : V)

/-- Indicator of one row of the auxiliary table. -/
def row (t x : V → Bool) : ℝ := if matchOn S t x then 1 else 0

/-- Indicator for any of the exceptional rows, centered around t. -/
def hole (p : Bool) (t x : V → Bool) : ℝ :=
  row S t x + if p then 0 else row S (flipAt a t) x + row S (flipAt b t) x

omit [DecidableEq V] in
/-- Changing the pattern and testing the input is symmetric. -/
theorem row_symm (t x : V → Bool) : row S t x = row S x t := by
  have he : matchOn S t x ↔ matchOn S x t :=
    ⟨fun h v hv => (h v hv).symm,fun h v hv => (h v hv).symm⟩
  simp only [row,he]

omit [DecidableEq V] in
/-- The tested input is inspected only on S. -/
theorem local_row (t : V → Bool) {x y : V → Bool}
    (h : ∀ v ∈ S, x v = y v) : row S t x = row S t y := by
  have he : matchOn S t x ↔ matchOn S t y :=
    ⟨fun g v hv => (h v hv).symm.trans (g v hv),fun g v hv => (h v hv).trans (g v hv)⟩
  simp only [row,he]

/-- The exceptional-row indicator ignores every input outside S. -/
theorem local_hole (p : Bool) (t : V → Bool) {x y : V → Bool}
    (h : ∀ v ∈ S, x v = y v) : hole S a b p t x = hole S a b p t y := by
  simp only [hole,local_row S _ h]

omit [DecidableEq V] in
private theorem incompatible {x t u : V → Bool} {v : V}
    (hv : v ∈ S) (hne : t v ≠ u v) (h : matchOn S t x) : ¬ matchOn S u x :=
  fun h' => hne ((h v hv).symm.trans (h' v hv))

/-- Distinct overrides never overlap. -/
theorem binary (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (p : Bool) (t x : V → Bool) :
    hole S a b p t x = 0 ∨ hole S a b p t x = 1 := by
  have h₁ : t a ≠ flipAt a t a := by simp [flipAt]
  have h₂ : t b ≠ flipAt b t b := by simp [flipAt]
  have h₃ : flipAt a t a ≠ flipAt b t a := by simp [flipAt,hab]
  by_cases ht : matchOn S t x
  · cases p <;> simp only [hole,row,ite_eq_left ht,ite_eq_right (incompatible S ha h₁ ht),
      ite_eq_right (incompatible S hb h₂ ht),Bool.false_eq_true,ite_false,ite_true] <;> norm_num
  by_cases hu : matchOn S (flipAt a t) x
  · cases p <;> simp only [hole,row,ite_eq_right ht,ite_eq_left hu,
      ite_eq_right (incompatible S ha h₃ hu),Bool.false_eq_true,ite_false,ite_true] <;> norm_num
  by_cases hv : matchOn S (flipAt b t) x
  · cases p <;> simp only [hole,row,ite_eq_right ht,ite_eq_right hu,ite_eq_left hv,
      Bool.false_eq_true,ite_false,ite_true] <;> norm_num
  cases p <;> simp only [hole,row,ite_eq_right ht,ite_eq_right hu,ite_eq_right hv,
    Bool.false_eq_true,ite_false,ite_true] <;> norm_num

variable [Fintype V]

/-- Every prescribed pattern has the same mass. -/
theorem probability (t : V → Bool) :
    uniformCube.expect (row S t) = 1/(2:ℝ)^S.card := by
  refine Eq.trans ?_ (match_probability S t)
  refine congrArg uniformCube.expect (funext fun x => ?_)
  by_cases h : matchOn S t x
  · rw [row,ite_eq_left h,ite_eq_left h]
  rw [row,ite_eq_right h,ite_eq_right h]

/-- Average over the uniformly frozen inputs of a realized table. -/
theorem average_x (p : Bool) (t : V → Bool) :
    uniformCube.expect (hole S a b p t) = count p/2^S.card := by
  unfold hole
  cases p <;> simp only [Bool.false_eq_true,ite_false,ite_true,Avg.add,
    Avg.constant,probability,count] <;> ring

/-- Average over the random translation, holding the assignment fixed. -/
theorem average_t (p : Bool) (x : V → Bool) :
    uniformCube.expect (fun t => hole S a b p t x) = count p/2^S.card := by
  have he (v : V) :
      uniformCube.expect (fun t => row S (flipAt v t) x) = 1/(2:ℝ)^S.card := by
    simp only [row_symm S _ x,uniformCube_expect,sum_flipAt]
    rw [← uniformCube_expect]
    exact probability S x
  have hr : uniformCube.expect (fun t => row S t x) = 1/(2:ℝ)^S.card := by
    simp only [row_symm S _ x]
    exact probability S x
  cases p <;> simp only [hole,Bool.false_eq_true,ite_false,ite_true,Avg.add,
    Avg.constant,he,hr,count] <;> ring

end Qatlib.Papers.QAOACSP16.MainResults.Holes
