/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Boundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reflection of momentum labels conjugates the insertion query
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}


variable [NeZero n]

omit [NeZero n] in
theorem root_form (p : Idx n) : tiMomentumRoot n p = ((primRoot (2*n))⁻¹)^p.val := by
  rw [tiMomentumRoot, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem root_reflect (r p : Idx n) :
    tiMomentumRoot n (reflect n r p) = tiMomentumRoot n r / tiMomentumRoot n p := by
  let u := (primRoot (2*n))⁻¹
  have hu : u ^ (2*n) = 1 :=
    (isPrimitiveRoot_primRoot (by have := NeZero.pos n; omega : 2*n ≠ 0)).inv.pow_eq_one
  have he (m : ℕ) : u ^ (m % (2*n)) = u ^ m := by
    calc
      _ = u ^ (m % (2*n) + 2*n*(m/(2*n))) := by rw [pow_add, pow_mul, hu, one_pow, mul_one]
      _ = u ^ m := by rw [Nat.mod_add_div]
  apply (eq_div_iff (root_ne p)).mpr
  rw [root_form, root_form, root_form, reflect_val, he, ← pow_add,
    show r.val+2*n-p.val+p.val = r.val+2*n by omega, pow_add, hu, mul_one]

theorem conjugate_ratio (r p q : Idx n) : ratio (reflect n r p) (reflect n r q) =
    star (ratio p q) := by
  have h (p : Idx n) : star (tiMomentumRoot n p) = (tiMomentumRoot n p)⁻¹ :=
    (Complex.inv_eq_conj
      (norm_eq_one_of_twisted_root (NeZero.pos n) _ (ti_momentum_root_parity n p))).symm
  rw [ratio, ratio, root_reflect, root_reflect, star_div₀, h, h]
  have hr := root_ne r
  have hp := root_ne p
  have hq := root_ne q
  field_simp

omit [NeZero n] in
theorem reflect_parity (r p q : Idx n) :
    (reflect n r p).val%2 = (reflect n r q).val%2 ↔ p.val%2 = q.val%2 := by
  rw [reflect_val, reflect_val, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n),
    Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  omega

theorem conjugate_query (r p q : Idx n) :
    queryAmp n (reflect n r p) (reflect n r q) = star (queryAmp n p q) := by
  by_cases h : p.val%2 = q.val%2
  · have he := (reflect_parity r p q).mpr h
    rw [queryAmp, queryAmp, ite_eq_right (by omega), ite_eq_right (by omega), star_zero]
  · have he := mt (reflect_parity r p q).mp h
    rw [change_basis _ _ he, change_basis _ _ h, cross _ _ he, cross _ _ h,
      conjugate_ratio]
    simp

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
