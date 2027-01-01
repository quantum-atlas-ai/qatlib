/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Unitary
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.AmplifyCore.Theorem4QuadraticSpeedupWithKnownAQuan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Precisely when the adjusted angle is smaller
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Phases

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore
open zoo_amplitude_amplification_known_a_exact

variable {θ α φ ϕ : ℝ} {m : ℕ}


/-- Relate the implementation's angle and count to the ceiling of the
real-valued number of iterations in the first construction of §2.1. -/
theorem ceiling_formula (ht : 0 < θ) (hp : θ < pi/2) :
    let a := sin θ ^ 2
    iterations a = ⌈ideal θ⌉₊ ∧
    angle a ≤ θ ∧
    (angle a = θ ↔ ideal θ = (⌈ideal θ⌉₊:ℝ)) ∧
    (angle a < θ ↔ ideal θ < (⌈ideal θ⌉₊:ℝ)) := by
  intro a
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have he : Real.arcsin (sqrt a) = θ := by
    rw [show a = sin θ ^ 2 from rfl,Real.sqrt_sq hs.le,
      Real.arcsin_sin (by linarith [Real.pi_pos]) hp.le]
  have hm : iterations a = ⌈ideal θ⌉₊ := by rw [iterations,he,ideal]
  refine ⟨hm,?_⟩
  rw [angle,hm]
  set m := ⌈ideal θ⌉₊
  have h : 0 < 4*(m:ℝ)+2 := by positivity
  have h₁ := ideal_eq ht
  have h₂ : ideal θ ≤ (m:ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ h,div_eq_iff h.ne',div_lt_iff₀ h]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right h₂ ht.le],⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hx
    apply mul_right_cancel₀ ht.ne'
    nlinarith only [h₁,hx]
  · intro hx
    rw [← hx]
    nlinarith only [h₁]
  · intro hx
    apply (mul_lt_mul_iff_left₀ ht).mp
    nlinarith only [h₁,hx]
  · intro hx
    nlinarith only [h₁,mul_lt_mul_of_pos_right hx ht]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {S : Set ℤ}

/-- No ancillary rotation is necessary when the target is reached at
an integral number of unmodified iterations. -/
theorem integral (hz : (0:ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (θ : ℝ) (ht : 0 < θ) (hp : θ < pi/2)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis ⟨0,hz⟩))‖ ^ 2)
    (m : ℕ) (hm : ideal θ = (m:ℝ)) :
    let e := basis ⟨0,hz⟩
    let P := goodProjection basis χ
    angle (sin θ ^ 2) = θ ∧
      ‖P ((step A e P)^[m] (A e))‖ ^ 2 = 1 := by
  intro e P
  constructor
  · apply (ceiling_formula ht hp).2.2.1.mpr
    rw [hm,Nat.ceil_natCast]
  · rw [quantum_amplitude_amplification_theorem2_success_sq hz basis A χ θ ht hp ha m,
      ← hm,ideal_eq ht,Real.sin_pi_div_two,one_pow]

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
