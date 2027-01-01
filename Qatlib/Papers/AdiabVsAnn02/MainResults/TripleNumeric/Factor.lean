/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Physical
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Directions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An accepted test diagonalizes the physical shifted form by congruence

The pivot certificate supplies every required nonzero denominator.
The change of coordinates is invertible and all signs in the resulting
diagonal form agree with the run.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

open Inertia

namespace Cert

variable {n : ℕ} (C : Cert n)

/-- The eliminator at every adjacent pair. -/
def ratio (i : Fin n) := C.bond i / C.pivot i.castSucc

private theorem relation (h : C.Accepted) (i : Fin n) :
    (C.diag i.succ : ℝ) =
      C.pivot i.succ + C.pivot i.castSucc * (C.ratio i)^2 := by
  rw [pivot_step C h i,← bond_sq,ratio]
  change (C.diag (i.val+1) : ℝ) = _
  field_simp [C.pivot_ne h i.castSucc]
  ring

/-- The exact real quadratic form after completing the squares in order. -/
theorem factorization (hb : 0 < C.b) (h : C.Accepted) (x : Fin (n+1) → ℝ) :
    C.scale * excess (symH 3 n C.time) C.level x =
      diagonal C.pivot (eliminate C.ratio x) := by
  rw [← scaled C hb]
  refine complete _ _ _ _ C.pivot_zero.symm (C.relation h) ?_ x
  intro i
  rw [ratio,mul_div_cancel₀ _ (C.pivot_ne h i.castSucc)]

/-- Nonnegativity is preserved after removing the positive scale. -/
theorem nonnegative (hb : 0 < C.b) (h : C.Accepted) {x : Fin (n+1) → ℝ}
    (hx : 0 ≤ diagonal C.pivot (eliminate C.ratio x)) :
    0 ≤ excess (symH 3 n C.time) C.level x := by
  apply le_of_mul_le_mul_left _ (C.positive hb)
  rwa [mul_zero,C.factorization hb h]

/-- A negative value is preserved after removing the positive scale. -/
theorem negative_excess (hb : 0 < C.b) (h : C.Accepted) {x : Fin (n+1) → ℝ}
    (hx : diagonal C.pivot (eliminate C.ratio x) < 0) :
    excess (symH 3 n C.time) C.level x < 0 := by
  apply lt_of_mul_lt_mul_left _ (C.positive hb).le
  rwa [mul_zero,C.factorization hb h]

end Cert

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
