/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.DBIMoments
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Curvature of the energy along one double-bracket rotation

Equations (96)–(101) of [GluzaEtAl2024ImagDBrak] freeze the generator
at the input pure state and vary one signed duration. Differentiating
the exact energy formula recovers both derivatives, including at zero
variance and at zero time.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

namespace DBICurvature

open DBIMoments DBIRotation

private def pulse (r t : ℝ) : ℝ := t * Real.sinc (t*r)

private theorem pulse_derivative (r t : ℝ) :
    HasDerivAt (pulse r) (Real.cos (t*r)) t := by
  by_cases hr : r = 0
  · subst r
    unfold pulse
    simpa using (hasDerivAt_id' t)
  have hp : pulse r = fun u => Real.sin (u*r) / r := by
    funext u
    rw [sin_sinc, mul_div_cancel_left₀ _ hr]
    rfl
  rw [hp]
  convert (((hasDerivAt_id' t).mul_const r).sin.div_const r) using 1
  field_simp

private theorem pulse_double (r t : ℝ) :
    pulse (2*r) t = pulse r t * Real.cos (t*r) := by
  by_cases hr : r = 0
  · simp [hr, pulse]
  apply mul_left_cancel₀ (show 2*r ≠ 0 from mul_ne_zero (by norm_num) hr)
  change 2*r * (t * Real.sinc (t*(2*r))) = 2*r * (t * Real.sinc (t*r) * Real.cos (t*r))
  rw [← sin_sinc, show t * (2*r) = 2*(t*r) by ring, Real.sin_two_mul, sin_sinc]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ψ : ι → ℂ}

/-- First derivative of the energy for a fixed initial state, valid at
every real duration. Its value at zero is minus twice the variance. -/
theorem energy_derivative (lam : ι → ℝ) (hψ : IsState ψ) (s : ℝ) :
    let V := energyVariance lam ψ
    let r := Real.sqrt V
    HasDerivAt (fun u => expectedEnergy lam (dbiStep lam u ψ))
      (-2 * Real.cos (s*(2*r)) * V + 2 * (s * Real.sinc (s*(2*r))) * third lam ψ) s := by
  intro V r
  have he : (fun u => expectedEnergy lam (dbiStep lam u ψ)) =
      fun u => (-2) * pulse (2*r) u * V + (pulse r u)^2 * third lam ψ +
        expectedEnergy lam ψ := by
    funext u
    rw [← sub_eq_iff_eq_add, energy_change lam hψ, pulse, pulse]
    rw [show u*(2*r) = 2*(u*r) by ring]
    unfold r V
    ring
  rw [he]
  have h := ((((pulse_derivative (2*r) s).const_mul (-2)).mul_const V).add
    (((pulse_derivative r s).pow 2).mul_const (third lam ψ))).add_const (expectedEnergy lam ψ)
  change HasDerivAt _ (-2 * Real.cos (s * (2*r)) * V + 2 * pulse (2*r) s * third lam ψ) s
  rw [pulse_double]
  convert h using 1
  ring

/-- The exact second derivative uses the same third central moment as
the expansion, with no time-direction restriction. -/
theorem second_derivative (lam : ι → ℝ) (hψ : IsState ψ) (s : ℝ) :
    let V := energyVariance lam ψ
    let r := Real.sqrt V
    iteratedDeriv 2 (fun u => expectedEnergy lam (dbiStep lam u ψ)) s =
      4*r * Real.sin (s*(2*r)) * V + 2 * Real.cos (s*(2*r)) * third lam ψ := by
  intro V r
  have hd : deriv (fun u => expectedEnergy lam (dbiStep lam u ψ)) =
      fun u => -2 * Real.cos (u*(2*r)) * V + 2 * pulse (2*r) u * third lam ψ :=
    funext fun u => (energy_derivative lam hψ u).deriv
  have h := (((((hasDerivAt_id' s).mul_const (2*r)).cos).const_mul (-2)).mul_const V).add
    (((pulse_derivative (2*r) s).const_mul 2).mul_const (third lam ψ))
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hd]
  apply h.deriv.trans
  ring

/-- Eqs. (85) and (98) at the origin. The energy slope is `-2 V` and its
curvature is twice the third central moment. -/
theorem derivatives_zero (lam : ι → ℝ) (hψ : IsState ψ) :
    let E := fun u => expectedEnergy lam (dbiStep lam u ψ)
    deriv E 0 = -2 * energyVariance lam ψ ∧
      iteratedDeriv 2 E 0 = 2 * third lam ψ := by
  exact ⟨by simpa using (energy_derivative lam hψ 0).deriv,
    by simpa using second_derivative lam hψ 0⟩

end DBICurvature

end Qatlib.Papers.ImagDBrak24.MainResults
