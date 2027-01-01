/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Modes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact reflection between site and bond coordinates

The shifted endpoint gives a Fourier multiplier −exp(−2iθ).
The phases in the definitions of the two pairs split this
multiplier into a real two-dimensional reflection with entries
cos θ and sin θ. Its inverse is the same reflection.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Real

/-- The first scalar reflection identity, independent of the cyclic boundary. -/
theorem first_coordinate (t : ℝ) (a b : ℂ) :
    wave t * (b - -wave (-(2*t)) * a) =
      cos t * (a+b) + sin t * (-Complex.I * (a-b)) := by
  rw [neg_mul,sub_neg_eq_add,mul_add,← mul_assoc,← wave_add,show t + -(2*t) = -t by ring,
    wave_trig,wave_trig,cos_neg,sin_neg,Complex.ofReal_neg]
  ring

/-- The second scalar reflection identity with the same phase convention. -/
theorem second_coordinate (t : ℝ) (a b : ℂ) :
    (-Complex.I * wave t) * (b + -wave (-(2*t)) * a) =
      sin t * (a+b) - cos t * (-Complex.I * (a-b)) := by
  rw [mul_assoc,neg_mul (wave _),← sub_eq_add_neg,mul_sub,← mul_assoc,← wave_add,
    show t + -(2*t) = -t by ring,wave_trig,wave_trig,cos_neg,sin_neg,Complex.ofReal_neg]
  linear_combination -(sin t : ℂ) * (a+b) * Complex.I_sq

variable {n : ℕ} (hn : Even (n+3)) (k : Site n) (ψ : Ket n) (hs : symmetric ψ)
include hn hs

/-- The bond difference as a reflection of the site amplitudes. -/
theorem forwardP :
    bondP k ψ = (cos (theta k):ℂ) • siteP k ψ + (sin (theta k):ℂ) • siteQ k ψ := by
  funext x
  simp only [bondP,siteP,siteQ,Pi.smul_apply,smul_eq_mul,mode_apply,loss_eq _ _ hs,
    Pi.add_apply,Pi.sub_apply]
  simp only [mul_add (weight k _),mul_sub (weight k _),Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [shift hn k (fun j => left j ψ x)]
  exact first_coordinate _ _ _

/-- The bond sum as the complementary row of the reflection. -/
theorem forwardQ :
    bondQ k ψ = (sin (theta k):ℂ) • siteP k ψ - (cos (theta k):ℂ) • siteQ k ψ := by
  funext x
  simp only [bondQ,siteP,siteQ,Pi.smul_apply,smul_eq_mul,mode_apply,gain_eq _ _ hs,
    Pi.add_apply,Pi.sub_apply]
  simp only [mul_add (weight k _),mul_sub (weight k _),Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [shift hn k (fun j => left j ψ x)]
  exact second_coordinate _ _ _

omit hn hs in
/-- The real trigonometric identity with complex scalars. -/
theorem trig (t : ℝ) : (sin t : ℂ)^2 + (cos t : ℂ)^2 = 1 := by
  exact_mod_cast sin_sq_add_cos_sq t

/-- The site sum recovered from the two bond coordinates. -/
theorem backwardP :
    siteP k ψ = (cos (theta k):ℂ) • bondP k ψ + (sin (theta k):ℂ) • bondQ k ψ := by
  rw [forwardP hn k ψ hs,forwardQ hn k ψ hs]
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -siteP k ψ x * trig (theta k)

/-- The complementary site coordinate recovered by the same reflection. -/
theorem backwardQ :
    siteQ k ψ = (sin (theta k):ℂ) • bondP k ψ - (cos (theta k):ℂ) • bondQ k ψ := by
  rw [forwardP hn k ψ hs,forwardQ hn k ψ hs]
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -siteQ k ψ x * trig (theta k)

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
