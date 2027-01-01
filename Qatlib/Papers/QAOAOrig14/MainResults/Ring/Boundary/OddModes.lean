/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.Twist
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Reflection
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Site and bond coordinates at the odd boundary

Using a sign at the wrap, the ordinary odd ring has the same
two-dimensional coordinate reflection as the marked even ring.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary

open Real Signal

variable {n : ℕ} (hn : Odd (n+3)) (k : Site n) (ψ : Ket n)

/-- Fourier component of the loss on the ordinary ring. -/
def oddP := wave (theta k) • mode k (fun j => difference j ψ)

/-- Complementary bond component. -/
def oddQ := (-Complex.I * wave (theta k)) • mode k (fun j => total j ψ)

variable (hs : symmetric ψ)
include hn hs

/-- The first row of the reflection, with an antiperiodic shift. -/
theorem odd_forwardP :
    oddP k ψ = (cos (theta k):ℂ) • siteP k ψ + (sin (theta k):ℂ) • siteQ k ψ := by
  funext x
  simp only [oddP,siteP,siteQ,Pi.smul_apply,smul_eq_mul,mode_apply,difference_eq _ _ hs,
    Pi.add_apply,Pi.sub_apply]
  simp only [mul_add (weight k _),mul_sub (weight k _),Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [signed_shift hn k (fun j => left j ψ x)]
  exact first_coordinate _ _ _

/-- The complementary row of the reflection. -/
theorem odd_forwardQ :
    oddQ k ψ = (sin (theta k):ℂ) • siteP k ψ - (cos (theta k):ℂ) • siteQ k ψ := by
  funext x
  simp only [oddQ,siteP,siteQ,Pi.smul_apply,smul_eq_mul,mode_apply,total_eq _ _ hs,
    Pi.add_apply,Pi.sub_apply]
  simp only [mul_add (weight k _),mul_sub (weight k _),Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [signed_shift hn k (fun j => left j ψ x)]
  exact second_coordinate _ _ _

/-- Recover the site sum from the physical bond components. -/
theorem odd_backwardP :
    siteP k ψ = (cos (theta k):ℂ) • oddP k ψ + (sin (theta k):ℂ) • oddQ k ψ := by
  rw [odd_forwardP hn k ψ hs,odd_forwardQ hn k ψ hs]
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -siteP k ψ x * trig (theta k)

/-- Recover the complementary site component. -/
theorem odd_backwardQ :
    siteQ k ψ = (sin (theta k):ℂ) • oddP k ψ - (cos (theta k):ℂ) • oddQ k ψ := by
  rw [odd_forwardP hn k ψ hs,odd_forwardQ hn k ψ hs]
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -siteQ k ψ x * trig (theta k)

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary
