/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Component.Orbit

@[expose] public section

/-!
# Moment conservation and marked mass in Eqs. (3.48)–(3.52)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Component

open Qatlib.Foundations.PureStateMath
open Word Finset

variable {M L : Type} [Fintype M] [Fintype L]

variable (β γ : ℝ) (η a : QState (StateIndex M L))

/-- The two residual second moments are exactly conserved. -/
theorem variance_law (t : ℕ) :
    let v := orbit β γ η a t
    mass (residual (good η) (good v)) = mass (residual (good η) (good a)) ∧
    mass (residual (bad η) (bad v)) = mass (residual (bad η) (bad a)) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨hg,hb⟩ := next β γ η a t
    dsimp only
    rw [hg,hb,conserved _ _ _ _ (phase_norm _),conserved _ _ _ _ norm_one]
    exact ih

/-- Formula (3.51) for the actual marked event. The residual mass includes
unmoving probabilities on all addresses where the reference vanishes. -/
theorem probability (t : ℕ) :
    success β γ η a t = mass (residual (good η) (good a)) +
      mass (good η) * ‖mean (good η) (good (orbit β γ η a t))‖^2 := by
  rw [success,marked,split (good η) (good _),(variance_law β γ η a t).1]

/-- Formula (3.52) for the complementary event. -/
theorem complement (t : ℕ) :
    mass (bad (orbit β γ η a t)) = mass (residual (bad η) (bad a)) +
      mass (bad η) * ‖mean (bad η) (bad (orbit β γ η a t))‖^2 := by
  rw [split (bad η) (bad _),(variance_law β γ η a t).2]

/-- The unmarked residual is an unavoidable failure contribution to the
success probability. No angle or iteration count can remove it. -/
theorem upper [DecidableEq M] [DecidableEq L] (hη : Normalized η) (ha : Normalized a) (t : ℕ) :
    success β γ η a t ≤ 1 - mass (residual (bad η) (bad a)) := by
  have hh := total _ (Word.normalized β γ η a hη ha t)
  rw [complement] at hh
  rw [success,marked]
  linarith only [hh,mul_nonneg (nonneg (bad η))
    (sq_nonneg ‖mean (bad η) (bad (orbit β γ η a t))‖)]

/-- Empty marked support of the reference freezes the marked probability,
even when the initial state has marked mass. -/
theorem zero_marked (hw : mass (good η) = 0) (t : ℕ) :
    success β γ η a t = mass (good a) := by
  rw [probability, split (good η) (good a), hw, zero_mul, zero_mul]

/-- Empty unmarked support freezes the same probability by normalization. -/
theorem zero_unmarked [DecidableEq M] [DecidableEq L]
    (hη : Normalized η) (ha : Normalized a) (hw : mass (bad η) = 0) (t : ℕ) :
    success β γ η a t = mass (good a) := by
  have hh := total _ (Word.normalized β γ η a hη ha t)
  have hi := total a ha
  rw [complement, hw, zero_mul] at hh
  rw [split (bad η) (bad a), hw, zero_mul] at hi
  rw [success,marked]
  linarith

end Qatlib.Papers.RecurGrover00.MainResults.Component
