/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two nested scopes with independent fair complements

This example is for the unrestricted full-scope reading only. Both
predicates are Boolean and their top coefficients are nonzero. For
one draw the smaller derivative support cancels a lower coefficient
of the larger table.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Nested

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality

/-- Three sites, with none the marked greedy variable. -/
abbrev Site := Option Bool

/-- A two-variable conjunction. -/
def binary : Predicate Site where
  scope := {none,some false}
  val x := (1+sgn (x none))*(1+sgn (x (some false)))/4
  locality x y h := by rw [h none (by simp),h (some false) (by simp)]

/-- A parity test on the same two variables, conditioned on a third. -/
def ternary : Predicate Site where
  scope := {none,some false,some true}
  val x := (1-sgn (x (some true)))*(1-sgn (x none)*sgn (x (some false)))/4
  locality x y h := by
    rw [h none (by simp),h (some false) (by simp),h (some true) (by simp)]

/-- Choose the table or its complement. -/
def signed (Q : Predicate Site) (p : Bool) : Predicate Site where
  scope := Q.scope
  val x := if p then Q.val x else 1-Q.val x
  locality x y h := by rw [Q.locality _ _ h]

/-- Prescribed table at each label. -/
def base (i : Fin 2) := if i = 0 then binary else ternary

/-- Two independent signs, with distinct nested scopes. -/
abbrev family : CSPFamily Site Bool where
  m := 2
  hm := by decide
  scope i := (base i).scope
  pred i := signed (base i)
  pred_scope _ _ := rfl
  law := uniformBool

/-- Every input realization gives two honest Boolean tables. -/
theorem boolean (i : Fin 2) (p : Bool) (x : Site → Bool) :
    (family.pred i p).val x = 0 ∨ (family.pred i p).val x = 1 := by
  fin_cases i <;> cases p <;> cases h₁ : x none <;> cases h₂ : x (some false) <;>
    cases h₃ : x (some true) <;> norm_num [family,base,signed,binary,ternary,h₁,h₂,h₃]

/-- Fair complementation gives pointwise typicality separately at each label. -/
theorem typical : family.Typical := by
  intro i
  change IsTypical (signed (base i)) uniformBool
  rw [Walsh.typical_iff]
  intro S hs
  rw [← Walsh.average uniformBool (fun p => (signed (base i) p).val)]
  have h (x : Site → Bool) : uniformBool.expect
      (fun p => (signed (base i) p).val x) = 1/2 := by
    rw [uniformBool_expect]
    simp only [signed,ite_true,Bool.false_eq_true,ite_false]
    ring
  rw [funext h,Walsh.constant _ hs]

/-- Exact slopes of the binary and ternary tables. -/
theorem slopes (p : Bool) :
    Greedy.slope (signed binary p) none =
        (fun x => sgn p/4 * (1 + charFun {some false} x)) ∧
    Greedy.slope (signed ternary p) none =
        (fun x => sgn p/4 * (charFun {some false,some true} x - charFun {some false} x)) := by
  constructor <;> funext x <;> cases p <;>
    simp [Greedy.slope,signed,binary,ternary,charFun] <;> ring

/-- Both top-scope coefficients are signed one quarter. -/
theorem coefficient (i : Fin 2) (p : Bool) :
    Walsh.coeff (family.pred i p).val (family.scope i) = sgn p/4 := by
  have hp (f g : (Site → Bool) → ℝ) (T : Finset Site) :
      Walsh.coeff (fun x => f x + g x) T = Walsh.coeff f T + Walsh.coeff g T := by
    simp only [Walsh.coeff,add_mul,uniformExpect_add]
  fin_cases i
  · have he := Bonami.odd_coeff none (signed binary p).val {some false}
    rw [← MeanRule.odd,(slopes p).1,Walsh.smul,hp,Walsh.constant _ (by simp),
      Walsh.orthogonal] at he
    simp only [Finset.mem_singleton,reduceCtorEq,ite_false,ite_true,zero_add,mul_one] at he
    exact he.symm
  · have he := Bonami.odd_coeff none (signed ternary p).val {some false,some true}
    rw [← MeanRule.odd,(slopes p).2,Walsh.smul,Walsh.sub,Walsh.orthogonal,
      Walsh.orthogonal] at he
    have h : ({some false}:Finset Site) ≠ {some false,some true} := by decide
    simp [h] at he
    exact he.symm

end Qatlib.Papers.QAOACSP16.MainResults.Nested
