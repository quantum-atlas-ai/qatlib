/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearDerivative
public import Qatlib.Papers.SwitchAdiab12.MainResults.Heisenberg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation in the moving frame

The ordered solution and its unitary transport are taken from the
Schrödinger construction for SwitchAdiab12. The evolution itself
follows the affine path without a switch at either endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Filter Set
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

namespace Data
variable (D : Data E) {s t : ℝ}

open Evolution
variable {T : ℝ}

/-- The scalar coefficient of the correction for the equation
with generator −iTH. -/
def weight (T : ℝ) : ℂ := -(-Complex.I*(T:ℂ))⁻¹

/-- The coefficient has modulus equal to the inverse duration. -/
theorem weight_norm (hT : 0 < T) : ‖weight T‖ = T⁻¹ := by
  simp [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]

/-- First-order correction to the instantaneous projection. -/
def corrected (T s : ℝ) := D.P s+weight T • D.X s

/-- The corrected projection in the moving frame. -/
def frame (T s : ℝ) := star (U D.H T s)*D.corrected T s*U D.H T s

/-- The moving-frame correction is continuous up to the endpoints. -/
theorem frame_continuous (T : ℝ) : ContinuousOn (D.frame T) (Icc (0:ℝ) 1) := by
  have hu := continuous_U D.smooth.continuous T
  have hc : ContinuousOn (D.corrected T) (Icc (0:ℝ) 1) :=
    D.continuous_P.add (D.continuous_X.const_smul (weight T))
  exact (hu.star.continuousOn.mul hc).mul hu.continuousOn

private theorem cancel (hs : s ∈ Ioo (0:ℝ) 1) (hT : 0 < T) :
    generator D.H T s*D.corrected T s-D.corrected T s*generator D.H T s = deriv D.P s := by
  let z := -Complex.I*(T:ℂ)
  have hx : z ≠ 0 := by
    unfold z
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hT.ne')
  have h₁ : z*weight T = -1 := by change z * -z⁻¹ = -1; rw [mul_neg,mul_inv_cancel₀ hx]
  have h := D.isolated s ⟨hs.1.le,hs.2.le⟩
  have h₂ : D.H s*D.P s-D.P s*D.H s = 0 := sub_eq_zero.mpr (h.mul_proj.trans h.proj_mul.symm)
  calc
    _ = z • (D.H s*D.P s-D.P s*D.H s) +
        (z*weight T) • (D.H s*D.X s-D.X s*D.H s) := by
      change (z • D.H s)*(D.P s+weight T • D.X s)-
        (D.P s+weight T • D.X s)*(z • D.H s) = _
      rw [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
        smul_add,smul_add,smul_sub,smul_sub,smul_smul,smul_smul]
      abel
    _ = _ := by rw [h₁,h₂,D.commutator hs,smul_zero,zero_add,neg_smul,one_smul,neg_neg]

/-- In the moving frame the derivative contains only the differentiated
correction, with no remaining factor of the physical duration. -/
theorem frame_derivative (hs : s ∈ Ioo (0:ℝ) 1) (hT : 0 < T) :
    HasDerivAt (D.frame T) (star (U D.H T s)*(weight T • deriv D.X s)*U D.H T s) s := by
  have hf : HasDerivAt (D.corrected T) (deriv D.P s+weight T • deriv D.X s) s :=
    (D.derivative_P hs).differentiableAt.hasDerivAt.add
      ((D.derivative_X hs).1.hasDerivAt.const_smul (weight T))
  have h := Evolution.frame_derivative D.smooth.continuous D.self T s hf
  rw [D.cancel hs hT,add_sub_cancel_left] at h
  exact h

/-- Operator norm estimate for the residual derivative. -/
theorem frame_bound (hs : s ∈ Ioo (0:ℝ) 1) (hT : 0 < T) :
    ‖deriv (D.frame T) s‖ ≤ T⁻¹*(48*D.g⁻¹^3*‖D.B‖^2) := by
  have hu := unitary_U D.smooth.continuous D.self T s
  rw [(D.frame_derivative hs hT).deriv,CStarRing.norm_mul_mem_unitary _ hu,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu),norm_smul,weight_norm hT]
  exact mul_le_mul_of_nonneg_left (D.derivative_X hs).2 (by positivity)

end Data

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
