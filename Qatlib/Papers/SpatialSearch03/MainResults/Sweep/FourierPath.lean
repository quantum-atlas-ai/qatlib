/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Synthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The ground and correction equations for the physical Hamiltonian

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_sub_state)

/-- The oracle acts in the phase-adjusted Fourier coordinates by subtracting
the arithmetic mean of the input coefficients. -/
theorem synthesis_hamiltonian (γ : ℝ) (w : V n d) (f : V n d → ℝ) (m : V n d) :
    Inner (mode m) (H γ w *ᵥ synthesis w f) =
      ((γ*energy m*f m - (∑ j, f j) / (n:ℝ)^d : ℝ) : ℂ) * conj (wave m w) := by
  have hs : (Real.sqrt ((n:ℝ)^d) : ℂ)⁻¹ * (Real.sqrt ((n:ℝ)^d) : ℂ)⁻¹ =
      (((n:ℝ)^d : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  rw [mode_H,synthesis_mode,synthesis_mark,mode_apply,map_mul,map_inv₀,Complex.conj_ofReal,
    ← Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    div_eq_mul_inv,← hs]
  simp only [Complex.ofReal_mul]
  ring

/-- Equivalence between the shifted scalar equations and the corresponding
matrix equation on the vertex register. -/
theorem synthesis_shift (γ e : ℝ) (w : V n d) (f g : V n d → ℝ)
    (h : ∀ m, (γ*energy m+e)*f m - (∑ j, f j)/(n:ℝ)^d = g m) :
    H γ w *ᵥ synthesis w f = synthesis w g - (e:ℂ) • synthesis w f := by
  apply modes_ext
  intro m
  rw [synthesis_hamiltonian,inner_sub_state,inner_smul_state,synthesis_mode,synthesis_mode,
    ← h m]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
  ring

/-- The normalized instantaneous ground vector on the vertex space. -/
def ground (w : V n d) (y : ℝ) := synthesis w (fun m => profile m y)

/-- The derivative of the instantaneous ground vector with respect to y. -/
def groundSlope (w : V n d) (y : ℝ) := synthesis w (fun m => tangent m y)

/-- The physical correction vector encoding the inverse on the tangent. -/
def correction (w : V n d) (y : ℝ) := synthesis w (fun m => transport m y)

/-- The derivative of the correction vector with respect to y. -/
def correctionSlope (w : V n d) (y : ℝ) := synthesis w (fun m => transportSlope m y)

/-- The trial shape satisfies the exact eigenvalue equation. -/
theorem ground_equation (w : V n d) (y : ℝ) :
    H (coupling n d y) w *ᵥ ground w y = ((-depth n d y : ℝ):ℂ) • ground w y := by
  have h (m : V n d) :
      (coupling n d y*energy m+depth n d y)*profile m y -
        (∑ j : V n d, profile j y)/(n:ℝ)^d = 0 := by
    rw [coupling,show y^2*depth n d y*energy m + depth n d y =
      depth n d y*(1+y^2*energy m) by ring]
    simp only [profile,← sum_div,← mul_div_assoc, mul_assoc _ (1+y^2*energy m),kernel_identity]
    rw [depth]
    ring
  have he := synthesis_shift (coupling n d y) (depth n d y) w (fun m => profile m y)
    (fun _ => 0) h
  have hz : synthesis w (fun _ => 0) = 0 := by
    funext x
    simp [synthesis,Matrix.mulVec,dotProduct]
  rw [hz,zero_sub,← neg_smul,← Complex.ofReal_neg] at he
  exact he

/-- The phase-adjusted reciprocal sends the tangent back through H−E₀. -/
theorem correction_equation (w : V n d) (y : ℝ) :
    H (coupling n d y) w *ᵥ correction w y =
      groundSlope w y - (depth n d y:ℂ) • correction w y := by
  apply synthesis_shift
  intro m
  rw [transport_sum,zero_div,sub_zero,transport_mode]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
