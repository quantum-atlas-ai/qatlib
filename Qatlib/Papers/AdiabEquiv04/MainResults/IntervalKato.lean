/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabBounds06.MainResults.Reduction

@[expose] public section

/-!
# Adiabatic comparison transports the ground projection on an interval

The comparison dynamics used for [AharonovEtAl2007Adiabatic], Claim 3.9,
transports the instantaneous ground space over the physical parameter
interval. The input to the globally defined ordered evolution may be a
continuous extension of the projection and its derivative on that interval.
-/

set_option autoImplicit false
noncomputable section

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Interval Topology
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabBounds06.MainResults

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The comparison propagator intertwines the endpoint projections. Its
globally continuous coefficient functions agree with the projection and
its derivative along the interval, including the endpoints. -/
theorem adiabatic_intertwining_on_interval {n : ℕ} (τ t : ℝ) (ht : 0 ≤ t)
    (H P Q V : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ u, (H u).IsHermitian) (hQ : ∀ u, (Q u)ᴴ = Q u)
    (hV : ∀ u, (V u)ᴴ = V u)
    (hHc : Continuous H) (hQc : Continuous Q) (hVc : Continuous V)
    (hEq : ∀ u ∈ Set.Icc 0 t, Q u = P u)
    (hDeriv : ∀ u ∈ Set.Icc 0 t, HasDerivAt P (V u) u)
    (hComm : ∀ u ∈ Set.Icc 0 t, H u * P u = P u * H u)
    (hProj : ∀ u ∈ Set.Icc 0 t, ∀ᶠ v in 𝓝 u, P v * P v = P v) :
    UτA τ H Q V t * P 0 = P t * UτA τ H Q V t := by
  let W := UτA τ H Q V
  let B := adiGenerator τ H Q V
  have hBc : Continuous B := by
    change Continuous (fun u => (Complex.I * (τ : ℂ)) • H u - (V u * Q u - Q u * V u))
    fun_prop
  have hW (u : ℝ) : HasDerivAt W (-(B u * W u)) u :=
    orderedEvolution_hasDerivAt B hBc 0 u
  have hBstar (u : ℝ) : (B u)ᴴ = -B u := by
    change (adiGenerator τ H Q V u)ᴴ = -adiGenerator τ H Q V u
    rw [adiGenerator_eq_I_adiHerm, Matrix.conjTranspose_smul,
      (adiHerm_isHermitian τ H Q V hH hQ hV u).eq,
      Complex.star_def, Complex.conj_I, neg_smul]
  have hWstar (u : ℝ) : HasDerivAt (fun v => (W v)ᴴ) ((W u)ᴴ * B u) u := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_mul, hBstar u, mul_neg, neg_neg] using (hW u).star
  have hTransport (u : ℝ) (hu : u ∈ Set.Icc 0 t) : P u * B u - B u * P u = V u := by
    have hD := hDeriv u hu
    have hDiff : V u * P u + P u * V u = V u :=
      (hD.mul hD).unique (hD.congr_of_eventuallyEq (hProj u hu))
    have hEqP : (fun v => P v * P v) =ᶠ[𝓝 u] P := hProj u hu
    have hIdem : P u * P u = P u := hEqP.eq_of_nhds
    have hDiag : P u * V u * P u = 0 := by
      have h := congrArg (fun C => P u * C) hDiff
      rw [mul_add, ← mul_assoc (P u) (V u), ← mul_assoc (P u) (P u), hIdem] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    let A := (Complex.I * (τ : ℂ)) • H u
    have hAB : P u * A = A * P u := by
      simp only [A, Matrix.smul_mul, Matrix.mul_smul, hComm u hu]
    have hB : B u = A - (V u * P u - P u * V u) := by
      change (Complex.I * (τ : ℂ)) • H u - (V u * Q u - Q u * V u) = _
      rw [hEq u hu]
    calc
      P u * B u - B u * P u =
          (P u * A - A * P u) + (V u * (P u * P u) + (P u * P u) * V u) -
            (P u * V u * P u + P u * V u * P u) := by rw [hB]; noncomm_ring
      _ = V u := by rw [hAB, sub_self, zero_add, hIdem, hDiag, add_zero, sub_zero, hDiff]
  have hDer (u : ℝ) (hu : u ∈ Set.uIcc 0 t) :
      HasDerivAt (fun v => (W v)ᴴ * P v * W v) 0 u := by
    rw [Set.uIcc_of_le ht] at hu
    convert ((hWstar u).mul (hDeriv u hu)).mul (hW u) using 1
    simp only [Pi.mul_apply]
    symm
    calc
      _ = (W u)ᴴ * (V u - (P u * B u - B u * P u)) * W u := by noncomm_ring
      _ = 0 := by rw [hTransport u hu, sub_self, mul_zero, zero_mul]
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) hDer intervalIntegrable_const
  have hW0 : W 0 = 1 := orderedEvolution_self B 0
  simp only [hW0, Matrix.conjTranspose_one, one_mul, mul_one,
    intervalIntegral.integral_zero] at hInt
  have hFixed : (W t)ᴴ * P t * W t = P 0 := sub_eq_zero.mp hInt.symm
  have hUnit : W t * (W t)ᴴ = 1 :=
    unitary_mul_conjTranspose (UτA_mem_unitary τ H Q V hH hQ hV hHc hQc hVc t)
  change W t * P 0 = P t * W t
  calc
    W t * P 0 = W t * ((W t)ᴴ * P t * W t) := congrArg (W t * ·) hFixed.symm
    _ = (W t * (W t)ᴴ) * P t * W t := by simp only [mul_assoc]
    _ = P t * W t := by rw [hUnit, one_mul]

end Qatlib.Papers.AdiabEquiv04.MainResults
