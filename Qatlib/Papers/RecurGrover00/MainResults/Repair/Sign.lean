/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Written.Closed

@[expose] public section

/-!
# Exact leading expression for the ordinary sign rotation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Repair

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Written

/-- At angle π the common denominator factor is the unmarked reference norm. -/
theorem sign_radius (hw : 0 ≤ w) (hu : w ≤ 1) : radius pi w = sqrt (1-w) := by
  have he := radius_sq hw hu (show 0 ≤ sin (pi/2) by simp)
  rw [Real.sin_pi_div_two,one_pow,mul_one] at he
  rw [← he,Real.sqrt_sq (radius_nonneg _ _)]

/-- For the sign rotation the exact transfer agrees with the weighted leading term. -/
theorem sign_transfer (hw : 0 < w) (hu : w < 1) (x y : ℂ) :
    transfer pi w x y = lead pi w y := by
  have hh := transfer_eq hw hu (show 0 < sin (pi/2) by simp) x y
  rw [sign_radius hw.le hu.le,Real.cos_pi_div_two,Complex.ofReal_zero,zero_mul,zero_mul,zero_add] at hh
  exact mul_left_cancel₀ (show (sqrt (1-w):ℂ) ≠ 0 by
    exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr hu)).ne') hh

/-- The leading formula (4.17) is exact at β=γ=π for arbitrary complex input. -/
theorem sign_exact (hw : 0 < w) (hu : w < 1) (x y : ℂ) (R : ℝ) :
    peak R w (z₁ pi pi w x y) (z₂ pi pi w x y) = rhs17 R pi w x y := by
  rw [exact_peak hw hu (show 0 < sin (pi/2) by simp),sign_transfer hw hu,rhs17]

/-- The upper envelope is one at the source's prescribed initial state U|s⟩. -/
theorem optimal {M L : Type} [Fintype M] [Fintype L]
    (η : QState (StateIndex M L)) (hη : Normalized η)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) :
    let w := mass (good η)
    let x := k η η
    let y := l η η
    x = 1 ∧ y = 1 ∧ mass (residual (good η) (good η)) = 0 ∧
      mass (residual (bad η) (bad η)) = 0 ∧
      peak (mass (residual (good η) (good η))) w (z₁ pi pi w x y) (z₂ pi pi w x y) = 1 := by
  intro w x y
  have hb : 0 < mass (bad η) := by linarith [total η hη]
  have hx : x = 1 := by unfold x; rw [k,mean,Component.self,div_self (by exact_mod_cast hw.ne')]
  have hy : y = 1 := by unfold y; rw [l,mean,Component.self,div_self (by exact_mod_cast hb.ne')]
  have hr : mass (residual (good η) (good η)) = 0 := by
    change mean (good η) (good η) = 1 at hx
    simp [mass,Component.residual,hx]
  have hs : mass (residual (bad η) (bad η)) = 0 := by
    change mean (bad η) (bad η) = 1 at hy
    simp [mass,Component.residual,hy]
  refine ⟨hx,hy,hr,hs,?_⟩
  have he := total_energy η η hη hη
  change _ + energy w x y = 1 at he
  rw [hr,hs,hx,hy] at he
  rw [sign_exact hw hu,hx,hy,hr,original hw.le hu.le pi 0 0 1 1 (by simpa using he)]
  simpa [relative] using pmax_optimal_one w (1-w) (by ring)

end Qatlib.Papers.RecurGrover00.MainResults.Repair
