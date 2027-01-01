/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Match.Loss
public import Qatlib.Papers.RecurGrover00.MainResults.Match.Vanishing

@[expose] public section

/-!
# The valid asymptotic attainment statement and the exact boundary
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Match

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

/-- A lower bound covering the three sufficient phase or zero-mean conditions. -/
theorem adjusted (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2))
    (x y : ℂ) (h : relative β x y = 0 ∨ x = 0 ∨ y = 0) :
    w*‖x‖^2 + (1-w)^2 * ‖y‖^2 ≤ score (scale w x) (transfer β w x y) := by
  rcases h with h|h|h
  · exact aligned_lower hw hu hs x y h
  · subst x
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,← empty_marked hw hu hs y]
    have hb := radius_bounds hw.le hu.le hs.le
    apply mul_le_of_le_one_left
    · exact le_trans (sq_nonneg _) (Equal.lower _ _).1
    simpa using pow_le_pow_left₀ (radius_nonneg β w) hb.2 2
  · subst y
    have hh := (Equal.lower (scale w x) (transfer β w x 0)).1
    rw [scale_norm,mul_pow,Real.sq_sqrt hw.le] at hh
    simpa using hh

/-- The adjusted real peak is within w of the ceiling under any of the
source conditions. The exact gap need not vanish at nonzero w. -/
theorem within {M L : Type} [Fintype M] [Fintype L]
    (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hs : 0 < sin (β/2))
    (h : relative β (k η a) (l η a) = 0 ∨ k η a = 0 ∨ l η a = 0) :
    let w := mass (good η)
    let R := mass (residual (good η) (good a))
    let x := k η a
    let y := l η a
    let P := peak R w (z₁ β β w x y) (z₂ β β w x y)
    0 ≤ 1 - mass (residual (bad η) (bad a)) - P ∧
    1 - mass (residual (bad η) (bad a)) - P ≤ w := by
  intro w R x y P
  refine ⟨sub_nonneg.mpr (ceiling β β η a hη ha hw hu (Equal.nontrivial hs)), ?_⟩
  have hb : ‖scale (1-w) y‖ ≤ 1 := (Repair.scaled_means η a hη ha).2
  have he := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [scale_norm,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hu.le),one_pow] at he
  have ht := total_energy η a hη ha
  change R + _ + energy w x y = _ at ht
  rw [show P = _ from exact_peak hw hu hs x y R]
  unfold energy at ht
  linarith only [adjusted hw hu hs x y h,ht,mul_le_mul_of_nonneg_left he hw.le]

end Qatlib.Papers.RecurGrover00.MainResults.Match
