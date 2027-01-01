/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.EdgeLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One layer of real two-site rotations along a fixed axis

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable (i : Fin d) (z : V n d) (a b : ZMod n)

def relativeSite (x : V n d) := x i - z i

omit [NeZero n] in
theorem relative_add (x : V n d) :
    relativeSite i z (x + step n i) = relativeSite i z x + 1 := by
  simp only [relativeSite,step,Pi.add_apply,Pi.single_eq_same]
  abel

omit [NeZero n] in
theorem relative_sub (x : V n d) :
    relativeSite i z (x - step n i) = relativeSite i z x - 1 := by
  simp only [relativeSite,step,Pi.sub_apply,Pi.single_eq_same]
  abel

/-- The same adjacent exchange is applied on every parallel line in
the selected coordinate direction. -/
def exchange (hab : a + 1 = b) (hne : a ≠ b) (c s : ℝ) (hu : c^2 + s^2 = 1) :
    EdgeLayer n d where
  mate x := if relativeSite i z x = a then x + step n i
    else if relativeSite i z x = b then x - step n i else x
  stay x := if relativeSite i z x = a then c else if relativeSite i z x = b then -c else 1
  move x := if relativeSite i z x = a then s else if relativeSite i z x = b then s else 0
  flip := by
    have hba : b - 1 = a := by rw [← hab,add_sub_cancel_right]
    intro x
    by_cases ha : relativeSite i z x = a
    · simp [ha,relative_add,hab,hne.symm]
    by_cases hb : relativeSite i z x = b
    · simp [hb,relative_sub,hba,hne.symm]
    simp [ha,hb]
  adjacent := by
    intro x
    split
    · exact .inr ⟨i,.inl rfl⟩
    · split
      · exact .inr ⟨i,.inr rfl⟩
      · exact .inl rfl
  common := by
    have hba : b - 1 = a := by rw [← hab,add_sub_cancel_right]
    intro x
    by_cases ha : relativeSite i z x = a
    · simp [ha,relative_add,hab,hne.symm]
    by_cases hb : relativeSite i z x = b
    · simp [hb,relative_sub,hba,hne.symm]
    simp [ha,hb]
  cancel := by
    have hba : b - 1 = a := by rw [← hab,add_sub_cancel_right]
    intro x
    by_cases ha : relativeSite i z x = a
    · simp [ha,relative_add,hab,hne.symm]
    by_cases hb : relativeSite i z x = b
    · simp [hb,relative_sub,hba,hne.symm]
    simp [ha,hb]
  unit := by
    intro x
    split_ifs <;> simp [hu]

theorem exchange_action (hab : a + 1 = b) (hne : a ≠ b) (c s : ℝ)
    (hu : c^2 + s^2 = 1) (ψ : QState (V n d)) (x : V n d) :
    ((exchange i z a b hab hne c s hu).gate *ᵥ ψ) x =
      if relativeSite i z x = a then c * ψ x + s * ψ (x + step n i)
      else if relativeSite i z x = b then -((c:ℂ)*ψ x) + s * ψ (x - step n i)
      else ψ x := by
  rw [EdgeLayer.action]
  by_cases ha : relativeSite i z x = a
  · simp [exchange,ha]
  by_cases hb : relativeSite i z x = b
  · simp [exchange,hb,hne.symm]
  simp [exchange,ha,hb]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
