/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sign-dependent resolution of the tie in Appendix A

A uniformly complemented three-bit multiplexer is typical.
Its two quadratic leading coefficients have opposite signs.
Choosing the positive one always selects a maximal support,
but the selected coefficient has positive mean.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Adaptive

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.CSPFamily
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Walsh

variable {V : Type} [DecidableEq V] (c l r : V)

/-- The output of a multiplexer is compared with an independent bit. -/
def test (p : Bool) (z : V → Bool) := ((cond (z c) (z l) (z r)) == p)

/-- Real-valued score of a Boolean test. -/
def bit (z : Bool) : ℝ := if z then 1 else 0

/-- Pick the left quadratic support for a positive draw and
the right quadratic support for the complementary draw. -/
def pick (p : Bool) : Finset V := if p then {c,l} else {c,r}

variable [Fintype V]

/-- A three-variable predicate and its complement. -/
def predicate (p : Bool) : Predicate V where
  scope := {c,l,r}
  val := fun z => bit (test c l r p z)
  locality := by
    intro z w h
    simp only [test,h c (by simp),h l (by simp),h r (by simp)]

/-- Typicality at every assignment. -/
theorem typical : IsTypical (predicate c l r) uniformBool := by
  rw [typical_iff]
  intro S hs
  rw [← average uniformBool (fun p => (predicate c l r p).val)]
  have he : (fun x => uniformBool.expect (fun p => (predicate c l r p).val x)) =
      fun _ => (1:ℝ)/2 := by
    funext x
    simp only [uniformBool,FinDist.expect,Fintype.sum_bool,predicate,test]
    cases (cond (x c) (x l) (x r)) <;> norm_num [bit]
  rw [he,constant _ hs]

variable (hcl : c ≠ l) (hcr : c ≠ r) (hlr : l ≠ r)
include hcl hcr

/-- The two degree-two terms appear with opposite signs. -/
theorem expansion (p : Bool) :
    (predicate c l r p).val = fun x =>
      1/2 - (-sgn p/4) * (charFun {l} x + charFun {r} x +
        charFun {c,l} x - charFun {c,r} x) := by
  funext x
  simp only [predicate,test,charFun,Finset.prod_singleton,
    Finset.prod_insert (show c ∉ ({l}:Finset V) by simpa using hcl),
    Finset.prod_insert (show c ∉ ({r}:Finset V) by simpa using hcr)]
  cases p <;> cases x c <;> cases x l <;> cases x r <;> norm_num [sgn,bit]

omit hcl hcr in
private theorem plus (f g : (V → Bool) → ℝ) (S : Finset V) :
    coeff (fun z => f z + g z) S = coeff f S + coeff g S := by
  simp only [coeff,uniformExpect,add_mul,Finset.sum_add_distrib,add_div]

/-- Projection formula for any nonconstant character. -/
theorem projection (p : Bool) {S : Finset V} (hs : S.Nonempty) :
    coeff (predicate c l r p).val S = 0 - (-sgn p/4) *
      ((if {l} = S then 1 else 0) + (if {r} = S then 1 else 0) +
        (if {c,l} = S then 1 else 0) - (if {c,r} = S then 1 else 0)) := by
  rw [expansion c l r hcl hcr,Walsh.sub,constant _ hs,Walsh.smul,Walsh.sub,
    plus,plus]
  simp only [orthogonal]

/-- No nonzero character exceeds the selected degree. -/
theorem high_zero (p : Bool) {S : Finset V} (hs : 2 < S.card) :
    coeff (predicate c l r p).val S = 0 := by
  have ha : ({l} : Finset V) ≠ S := by rintro rfl;simp at hs
  have hb : ({r} : Finset V) ≠ S := by rintro rfl;simp at hs
  have hu : ({c,l} : Finset V) ≠ S := by rintro rfl;simp [hcl] at hs
  have hv : ({c,r} : Finset V) ≠ S := by rintro rfl;simp [hcr] at hs
  rw [projection c l r hcl hcr p (Finset.card_pos.mp (by omega))]
  simp [ha,hb,hu,hv]

include hlr

/-- The full declared support has vanishing coefficient. -/
theorem full_zero (p : Bool) :
    coeff (predicate c l r p).val (predicate c l r p).scope = 0 :=
  high_zero c l r hcl hcr p (by simp [predicate,hcl,hcr,hlr])

/-- The selected coefficient is deterministically positive,
including on the complementary predicate. -/
theorem positive (p : Bool) :
    coeff (predicate c l r p).val (pick c l r p) = 1/4 := by
  have h : ({c,l} : Finset V) ≠ {c,r} := by
    intro he
    have : l ∈ ({c,r} : Finset V) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp [hlr,hcl.symm] at this
  have he (a b : V) (hb : c ≠ b) : ({a} : Finset V) ≠ {c,b} := by
    intro he'
    have := congrArg Finset.card he'
    simp [hb] at this
  rw [projection c l r hcl hcr p (by cases p <;> simp [pick])]
  cases p <;> norm_num [pick,sgn,h,h.symm,he l _ hcl,he r _ hcl,he l _ hcr,he r _ hcr]

end Qatlib.Papers.QAOACSP16.MainResults.Adaptive
