/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.ParamFacts
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-point square-character sum over an odd finite field

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Paley

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {x y z : F} {a : ℕ}

/-- Send the missing point of the ratio map to its omitted value 1. -/
def ratio (x y z : F) := if z = y then 1 else (z-x)/(z-y)

omit [Fintype F] in
/-- A point other than the denominator zero does not map to one. -/
theorem ratio_ne (h : x ≠ y) (hz : z ≠ y) : ratio x y z ≠ 1 := by
  rw [ratio,ite_eq_right hz,Ne,div_eq_iff (sub_ne_zero.mpr hz),one_mul]
  exact fun e => h (sub_right_inj.mp e)

omit [Fintype F] in
/-- The extended map is injective when the two shifts are distinct. -/
theorem ratio_injective (h : x ≠ y) : Function.Injective (ratio x y) := by
  intro z u e
  by_cases hz : z = y
  · subst z
    by_contra hn
    exact ratio_ne h (Ne.symm hn) (e.symm.trans (by simp [ratio]))
  by_cases hu : u = y
  · subst u
    exact (ratio_ne h hz (e.trans (by simp [ratio]))).elim
  rw [ratio,ratio,ite_eq_right hz,ite_eq_right hu,
    div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hu)] at e
  have he : (z-u)*(x-y) = 0 := by
    linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h))

/-- The product of the two characters agrees with the character of
the ratio, except for the explicitly counted extra value. -/
theorem ratio_value (x y z : F) :
    quadraticChar F (ratio x y z) =
      quadraticChar F (z-x)*quadraticChar F (z-y) + if z = y then 1 else 0 := by
  by_cases h : z = y
  · subst z
    simp [ratio]
  have he : (z-x)/(z-y) * (z-y)^2 = (z-x)*(z-y) := by
    rw [pow_two,← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  have hv := congrArg (quadraticChar F) he
  rw [map_mul,quadraticChar_sq_one' (sub_ne_zero.mpr h),mul_one,map_mul] at hv
  simpa [ratio,h] using hv

/-- Correlation of two distinct translates is exactly minus one. -/
theorem pair_sum (hc : ringChar F ≠ 2) (h : x ≠ y) :
    ∑ z, quadraticChar F (z-x)*quadraticChar F (z-y) = -1 := by
  let e := Equiv.ofBijective (ratio x y)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ratio_injective h,rfl⟩)
  have he : ∑ z, quadraticChar F (ratio x y z) = 0 :=
    (e.sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)
  simp_rw [ratio_value] at he
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at he
  omega

end Paley

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
