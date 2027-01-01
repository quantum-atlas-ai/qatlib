/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Quartic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exhaustion of real roots by four disjoint intervals

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Spectrum

open Matrix CubicSpectrum
variable {n γ x z s t : ℝ}

/-- A real monic quartic in descending degree order. -/
def quart (A B C D x : ℝ) := x^4+A*x^3+B*x^2+C*x+D

private theorem pairs {A B C D a b : ℝ} (ha : quart A B C D a = 0)
    (hb : quart A B C D b = 0) (hne : a ≠ b) :
    (a+b)*(a^2+b^2)+A*(a^2+a*b+b^2)+B*(a+b)+C = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold quart at ha hb
  linear_combination ha - hb

private theorem triples {A B C D a b c : ℝ}
    (ha : quart A B C D a = 0) (hb : quart A B C D b = 0) (hc : quart A B C D c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a^2+b^2+c^2+a*b+b*c+c*a+A*(a+b+c)+B = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
  linear_combination pairs ha hb hab - pairs ha hc hac

private theorem total {A B C D a b c d : ℝ}
    (ha : quart A B C D a = 0) (hb : quart A B C D b = 0)
    (hc : quart A B C D c = 0) (hd : quart A B C D d = 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a+b+c+d+A = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hcd)
  linear_combination triples ha hb hc hab hac hbc - triples ha hb hd hab had hbd

/-- Four strictly ordered roots exhaust a monic quartic. The argument
uses only differences of polynomial identities. -/
theorem four_roots {A B C D a b c d : ℝ}
    (ha : quart A B C D a = 0) (hb : quart A B C D b = 0)
    (hc : quart A B C D c = 0) (hd : quart A B C D d = 0)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hx : quart A B C D x = 0) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  by_cases he : x = a
  · exact Or.inl he
  by_cases hf : x = b
  · exact Or.inr (Or.inl hf)
  by_cases hg : x = c
  · exact Or.inr (Or.inr (Or.inl hg))
  have hac := hab.trans hbc
  have t := total ha hb hc hd hab.ne hac.ne (hac.trans hcd).ne hbc.ne (hbc.trans hcd).ne hcd.ne
  have e := total ha hb hc hx hab.ne hac.ne (Ne.symm he) hbc.ne (Ne.symm hf) (Ne.symm hg)
  exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- The exact determinant belongs to the monic quartic family at all real rates. -/
theorem monic (n γ : ℝ) : ∃ A B C D : ℝ, char n γ = quart A B C D := by
  let a := γ*(n-2)
  let b := 2*γ*(n-4)
  let c := 3*γ*(n-6)
  let p := 3*γ^2*(n-3)
  let q := 8*γ^2*(n-4)
  let r := 9*γ^2*(n-5)
  refine ⟨(1+a)+(b+c), (a-p)+(b*c-r)+(1+a)*(b+c)-q,
    (1+a)*(b*c-r)+(a-p)*(b+c)-q*(1+c), (a-p)*(b*c-r)-q*c,?_⟩
  funext x
  change continuant (x+1) (x+a) (x+b) (x+c) p q r = _
  rw [continuant,quart]
  ring

/-- Exhaustion applies to the exact four-state Hamiltonian, including
parameter values for which the unmarked graph has degenerate eigenvalues. -/
theorem exhaustive {a b c d : ℝ} (ha : char n γ a = 0) (hb : char n γ b = 0)
    (hc : char n γ c = 0) (hd : char n γ d = 0)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hx : char n γ x = 0) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  obtain ⟨A,B,C,D,h⟩ := monic n γ
  rw [h] at ha hb hc hd hx
  exact four_roots ha hb hc hd hab hbc hcd hx

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
