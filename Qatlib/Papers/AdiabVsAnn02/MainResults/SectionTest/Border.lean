/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Pivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One change of the border variable removes one negative square

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

/-- When free is true one may choose the auxiliary value. Otherwise
the bound has to hold for every fixed value. -/
def Pass (free : Bool) (F : ℝ → ℝ) : Prop :=
  ∀ y, ∃ z, (free = false → z = y) ∧ 0 ≤ F z

/-- A pointwise larger residual preserves the same freedom. -/
theorem Pass.mono {F G : ℝ → ℝ} (h : Pass q F) (hle : ∀ z, F z ≤ G z) : Pass q G := by
  intro y
  obtain ⟨z,hz,hu⟩ := h y
  exact ⟨z,hz,hu.trans (hle z)⟩

/-- Permit a negative pivot only before the single border choice is
used, and only when its coefficient is nonzero. -/
def Frame.allowed (V : Frame) (D : ℤ) (free : Bool) : Bool :=
  V.exactStep D && decide (0 < V.pivot*D ∨
    (V.pivot*D < 0 ∧ free = true ∧ V.strip.z ≠ 0))

/-- The sign of the pivot divided by D decides whether the choice remains. -/
def Frame.remaining (V : Frame) (D : ℤ) (free : Bool) : Bool :=
  if 0 < V.pivot*D then free else false

/-- Only a nonzero pivot may become the next denominator. -/
theorem Frame.pivot_ne {V : Frame} (h : V.allowed D q = true) : V.pivot ≠ 0 := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  intro hz
  simp [hz] at h

/-- The choice of a scalar can be carried back through one elimination
step. At a negative pivot the tail estimate is needed for every scalar. -/
theorem Frame.lift {V : Frame} (h : V.allowed D q = true) (hd : D ≠ 0)
    (x a b c d : ℝ) (G : ℝ → ℝ)
    (hs : Pass (V.remaining D q) (fun z => (V.next D).value a b c d z/V.pivot+G z)) :
    Pass q (fun z => V.value x a b c d z/D+G z) := by
  have hp := pivot_ne h
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨he,hp'|⟨hn,hq,hu⟩⟩
  · rw [remaining,ite_eq_left hp'] at hs
    refine hs.mono fun z => ?_
    rw [schur he hd hp,add_assoc]
    have hpos : (0:ℝ) < V.pivot*(D:ℝ) := by exact_mod_cast hp'
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hpos.le)
  rw [remaining,ite_eq_right (not_lt.mpr hn.le)] at hs
  obtain ⟨w,hw⟩ := Frame.cancel hu x a b c d
  obtain ⟨z,hz,hg⟩ := hs w
  rw [hz rfl] at hg
  intro y
  refine ⟨w,by simp [hq],?_⟩
  dsimp only at hg ⊢
  rw [schur he hd hp,hw]
  simpa using hg

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
