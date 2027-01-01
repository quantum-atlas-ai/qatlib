/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Component.Readout

@[expose] public section

/-!
# Primed evolution for supported addresses and formulas without division
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Component

open Qatlib.Foundations.PureStateMath
open Word Finset

variable {M L : Type} [Fintype M] [Fintype L]

variable (β γ : ℝ) (η a : QState (StateIndex M L))

/-- Equation (3.46), valid on every supported marked coordinate even if
other coordinates of the reference are zero. -/
theorem marked_prime (t : ℕ) (i : M) (h : good η i ≠ 0) :
    let v := orbit β γ η a t
    good v i = good η i * (mean (good η) (good v) +
      (-1)^t * Complex.exp (Complex.I * ((t : ℂ) * γ)) *
        (primed (good η) (good a) i - mean (good η) (good a))) := by
  intro v
  have he := marked_evolution β γ η a t i
  dsimp only at he
  rw [residual_prime _ _ i h, ← neg_one_mul, mul_pow, phase, exp_I_pow] at he
  unfold v
  rw [he]
  ring

/-- Equation (3.47) with a constant unmarked deviation and alternating sign. -/
theorem unmarked_prime (t : ℕ) (i : L) (h : bad η i ≠ 0) :
    let v := orbit β γ η a t
    bad v i = bad η i * (mean (bad η) (bad v) +
      (-1)^t * (primed (bad η) (bad a) i - mean (bad η) (bad a))) := by
  intro v
  have he := unmarked_evolution β γ η a t i
  dsimp only at he
  rw [residual_prime _ _ i h] at he
  unfold v
  rw [he]
  ring

/-- The weighted variances in (3.48) and (3.49) are constant on full support. -/
theorem prime_variances (t : ℕ) (h : ∀ i, η i ≠ 0)
    (hm : mass (good η) ≠ 0) (hl : mass (bad η) ≠ 0) :
    let v := orbit β γ η a t
    variance (good η) (good v) = variance (good η) (good a) ∧
    variance (bad η) (bad v) = variance (bad η) (bad a) := by
  intro v
  have h₁ : ∀ i, good η i ≠ 0 := fun i => h (.inl i)
  have h₂ : ∀ i, bad η i ≠ 0 := fun i => h (.inr i)
  obtain ⟨x,y⟩ := variance_law β γ η a t
  constructor
  · apply mul_left_cancel₀ hm
    rwa [variance_prime _ _ h₁ hm, variance_prime _ _ h₁ hm]
  · apply mul_left_cancel₀ hl
    rwa [variance_prime _ _ h₂ hl, variance_prime _ _ h₂ hl]

end Qatlib.Papers.RecurGrover00.MainResults.Component
