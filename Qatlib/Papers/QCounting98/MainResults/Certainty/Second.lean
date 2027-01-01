/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Certainty.Matched
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Integral and nonintegral branches of the second certainty method
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Certainty

open Real (pi sin cos)
open Qatlib.Papers.AmpEstBrass00.MainResults.Phases

variable {θ α φ ϕ : ℝ}

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {S : Set ℤ}

/-- Nonintegral target counts require exactly one step beyond the floor. -/
theorem extra_step (hp : 0 < θ) (hu : θ < pi/2)
    (h : (⌊ideal θ⌋₊ : ℝ) ≠ ideal θ) : ⌈ideal θ⌉₊ = ⌊ideal θ⌋₊ + 1 := by
  have he : (⌊ideal θ⌋₊ : ℝ) < ideal θ :=
    lt_of_le_of_ne (Nat.floor_le (ideal_positive hp hu).le) h
  exact le_antisymm (Nat.ceil_le_floor_add_one _) (Nat.lt_ceil.mpr he)

/-- Multiplying the call count by the initial success amplitude gives a quantity
in `[1, 4]`. Both methods use this same number of forward and inverse accesses. -/
theorem cost_order (hp : 0 < θ) (hu : θ < pi/2) :
    let n := 2 * (⌈ideal θ⌉₊ : ℝ) + 1
    1 ≤ n * sin θ ∧ n * sin θ ≤ 4 := by
  intro n
  have hl := Nat.le_ceil (ideal θ)
  have hh := Nat.ceil_lt_add_one (ideal_positive hp hu).le
  have he := ideal_eq hp
  have hs := Real.mul_le_sin hp.le hu.le
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hs
  have hn : 0 ≤ n := by unfold n; positivity
  have hlo : pi / 2 ≤ n * θ := by
    unfold n
    linarith only [he, mul_le_mul_of_nonneg_right hl hp.le]
  have hhi : (n - 2) * θ ≤ pi / 2 := by
    unfold n
    linarith only [he, mul_le_mul_of_nonneg_right hh.le hp.le]
  have hn' : 0 ≤ n - 2 := by
    have hz : 0 < ⌈ideal θ⌉₊ := Nat.ceil_pos.mpr (ideal_positive hp hu)
    have hz' : (1 : ℝ) ≤ ⌈ideal θ⌉₊ := by exact_mod_cast hz
    unfold n
    linarith
  constructor
  · apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
    linarith only [hlo, mul_le_mul_of_nonneg_left hs hn]
  linarith only [hhi, mul_le_mul_of_nonneg_left (Real.sin_le hp.le) hn',
    Real.sin_le_one θ, Real.pi_lt_d2]

/-- The second construction is an explicit finite sequence. The final matched
iterate is omitted exactly when the ideal count is integral. -/
theorem second (hz : (0 : ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (hp : 0 < θ) (hu : θ < pi/2)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis ⟨0, hz⟩))‖ ^ 2) :
    let e := basis ⟨0, hz⟩
    let P := goodProjection basis χ
    let m := ⌊ideal θ⌋₊
    ∃ w : List Instruction,
      ((m : ℝ) = ideal θ ∧ w = ordinary m ∨
        (m : ℝ) < ideal θ ∧ ∃ φ ϕ, matchesAngle θ φ ϕ ∧ w = adjusted m φ ϕ) ∧
      calls w = 2 * ⌈ideal θ⌉₊ + 1 ∧ marks w = ⌈ideal θ⌉₊ ∧
      ‖P (run A e P w e)‖ ^ 2 = 1 := by
  intro e P m
  rcases eq_or_ne (m : ℝ) (ideal θ) with he | he
  · have hm : ⌈ideal θ⌉₊ = m := by rw [← he, Nat.ceil_natCast]
    refine ⟨ordinary m, Or.inl ⟨he, rfl⟩, ?_⟩
    rw [ordinary_action, hm]
    exact ⟨(ordinary_cost m).1, (ordinary_cost m).2,
      (integral hz basis A χ θ hp hu ha m he.symm).2⟩
  obtain ⟨u, v, h₁, h₂, h₃, h₄, hc, hh⟩ := select hp hu he
  have hm : ⌈ideal θ⌉₊ = m + 1 := extra_step hp hu he
  have hl : (m : ℝ) < ideal θ := lt_of_le_of_ne (Nat.floor_le (ideal_positive hp hu).le) he
  refine ⟨adjusted m u v, Or.inr ⟨hl, u, v, hh, rfl⟩, ?_⟩
  rw [hm]
  exact ⟨(adjusted_cost m u v).1, (adjusted_cost m u v).2,
    (exact_last hz basis A χ hp hu ha m h₁ h₂ h₃ h₄ hc).2⟩

end Qatlib.Papers.QCounting98.MainResults.Certainty
