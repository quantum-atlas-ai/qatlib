/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Schrodinger
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Transport of a whole spectral projection

For [ElgartHagedorn2012SwitchAdiab, (II.1)] we evolve the initial
projection by unitary conjugation. This works in the presence of
degeneracy. Each initial vector in its range follows the same propagator.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Evolution

open Filter Set

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {H : ℝ → (E →L[ℂ] E)}

/-- Unitary transport of the initial operator P to rescaled time s. -/
def transport (H : ℝ → (E →L[ℂ] E)) (τ : ℝ) (P : (E →L[ℂ] E)) (s : ℝ) : (E →L[ℂ] E) :=
  U H τ s * P * star (U H τ s)

/-- At the initial time transport acts as the identity on every operator. -/
theorem transport_initial (hc : Continuous H) (τ : ℝ) (P : (E →L[ℂ] E)) :
    transport H τ P 0 = P := by simp [transport, initial hc]

/-- Transport preserves idempotence and self-adjointness for an orthogonal
initial projection of arbitrary multiplicity. -/
theorem transport_projection (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    {P : (E →L[ℂ] E)} (hp : P * P = P) (hP : IsSelfAdjoint P) (τ s : ℝ) :
    transport H τ P s * transport H τ P s = transport H τ P s ∧
      IsSelfAdjoint (transport H τ P s) := by
  unfold transport
  constructor
  · rw [← mul_assoc, ← mul_assoc, mul_assoc _ (star (U H τ s)) (U H τ s),
      (unitary_U hc hh τ s).1, mul_one, mul_assoc _ P P, hp]
  · show star _ = _
    rw [star_mul, star_star, star_mul, show star P = P from hP, mul_assoc]

/-- The transported operator solves the Heisenberg equation with its initial value
fixed at time zero and the sign convention of (II.1). -/
theorem transport_derivative (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (τ : ℝ) (P : (E →L[ℂ] E)) (s : ℝ) :
    HasDerivAt (transport H τ P) ((-Complex.I * (τ : ℂ)) •
      (H s * transport H τ P s - transport H τ P s * H s)) s := by
  have h := ((derivative hc τ s).mul_const P).fun_mul (derivative_adjoint hc hh τ s)
  convert h using 1
  · rfl
  unfold transport generator
  simp only [mul_neg, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, mul_assoc, sub_eq_add_neg]

/-- Transport of a projection fixes the evolved state of every vector initially
in its range, with no rank-one assumption. -/
theorem transport_state (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    {P : (E →L[ℂ] E)} {v : E} (h : P v = v) (τ s : ℝ) :
    transport H τ P s (state H τ v s) = state H τ v s := by
  unfold state transport
  rw [← mul_apply_eq_comp, mul_assoc (U H τ s * P), (unitary_U hc hh τ s).1,
    mul_one, mul_apply_eq_comp, h]

/-- Differentiating an operator in the moving frame cancels its commutator
with the generator of evolution. -/
theorem frame_derivative (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (τ s : ℝ) {F : ℝ → (E →L[ℂ] E)} {Y : (E →L[ℂ] E)} (hf : HasDerivAt F Y s) :
    HasDerivAt (fun t => star (U H τ t) * F t * U H τ t)
      (star (U H τ s) * (Y - (generator H τ s * F s - F s * generator H τ s)) * U H τ s) s := by
  convert ((derivative_adjoint hc hh τ s).fun_mul hf).fun_mul (derivative hc τ s) using 1
  noncomm_ring

/-- A derivative in the moving frame determines the exact error in the original frame.
The input G is the residual after subtracting the generator commutator from F′. -/
theorem frame_integral (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (τ : ℝ) {F G : ℝ → (E →L[ℂ] E)} (hG : Continuous G)
    (hf : ∀ t, HasDerivAt F ((generator H τ t * F t - F t * generator H τ t) + G t) t)
    (s : ℝ) :
    star (U H τ s) * F s * U H τ s - F 0 =
      ∫ r in (0 : ℝ)..s, star (U H τ r) * G r * U H τ r := by
  let U₀ := U H τ
  have hu := continuous_U hc τ
  have hd (t : ℝ) : HasDerivAt (fun r => star (U₀ r) * F r * U₀ r)
      (star (U₀ t) * G t * U₀ t) t := by
    have h := frame_derivative hc hh τ t (hf t)
    rw [add_sub_cancel_left] at h
    exact h
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
    (fun t _ => hd t) (((hu.star.mul hG).mul hu).intervalIntegrable _ _)
  simpa only [U₀, initial hc, star_one, one_mul, mul_one] using ht.symm

/-- Exact variation of constants using the same two-time propagator in both
directions. Integrating the transported residual recovers F(s) minus the transport of F(0). -/
theorem duhamel (hc : Continuous H) (hh : ∀ s, IsSelfAdjoint (H s))
    (τ : ℝ) {F G : ℝ → (E →L[ℂ] E)} (hG : Continuous G)
    (hf : ∀ t, HasDerivAt F ((generator H τ t * F t - F t * generator H τ t) + G t) t)
    (s : ℝ) :
    F s - transport H τ (F 0) s =
      ∫ r in (0 : ℝ)..s, propagator H τ s r * G r * propagator H τ r s := by
  let L := ContinuousLinearMap.mulLeftRight ℝ (E →L[ℂ] E) (U H τ s) (star (U H τ s))
  have hu := continuous_U hc τ
  have hi : Continuous (fun r => star (U H τ r) * G r * U H τ r) := (hu.star.mul hG).mul hu
  have h := congrArg L (frame_integral hc hh τ hG hf s)
  rw [map_sub, ← L.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)] at h
  have hl : L (star (U H τ s) * F s * U H τ s) = F s := by
    dsimp only [L, ContinuousLinearMap.mulLeftRight_apply]
    rw [← mul_assoc, ← mul_assoc, (unitary_U hc hh τ s).2, one_mul, mul_assoc,
      (unitary_U hc hh τ s).2, mul_one]
  rw [hl] at h
  simpa only [L, ContinuousLinearMap.mulLeftRight_apply, transport, propagator, mul_assoc] using h

end Qatlib.Papers.SwitchAdiab12.MainResults.Evolution
