/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both centered probabilities and the complex phase they measure

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Readout

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {α β γ η ξ : ℂ}
variable {v₀ v₁ w₀ w₁ r₀ r₁ : EuclideanSpace ℂ (Fin D)}
variable {j k₀ k₁ : Fin D}


/-- Pair of centered probabilities before choosing an angle branch. -/
def signal (U : Matrix (Fin D) (Fin D) ℂ) (v w : EuclideanSpace ℂ (Fin D)) :=
  ((2*probability U v w 1-1:ℝ):ℂ) + ((2*probability U v w Complex.I-1:ℝ):ℂ)*Complex.I

/-- Centering removes the two diagonal probabilities and retains the interference. -/
theorem predicted (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hα : ‖α‖ = 1) :
    2*prediction a b α - 1 = (star a * (α*b)).re := by
  rw [prediction,@norm_add_sq ℂ _ _ _ _,RCLike.inner_apply',norm_mul,ha,hα,hb]
  change 2 * ((1^2 + 2*((starRingEnd ℂ) a*(α*b)).re + (1*1)^2)/4) - 1 = _
  rw [starRingEnd_apply]
  ring

/-- Phase represented by the ideal pair, in the orientation fixed by the measurements. -/
theorem reference (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ((2*prediction a b 1-1:ℝ):ℂ) +
    ((2*prediction a b Complex.I-1:ℝ):ℂ)*Complex.I = a*star b := by
  rw [predicted ha hb (norm_one (α:=ℂ)),predicted ha hb Complex.norm_I,one_mul,
    RCLike.star_def]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- The two measured probabilities retain a nonperturbative estimate on the phase circle. -/
theorem signal_error (hu : U ∈ unitaryGroup _ ℂ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪v,w⟫_ℂ=0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hv₀ : act U v₀ = a • v₀) (hv₁ : act U v₁ = b • v₁) :
    ‖signal U v w - a*star b‖ ≤
      16*(‖remainder v₀ v‖^2+‖remainder v₁ w‖^2) := by
  have h (α : ℂ) (hα : ‖α‖=1) :
      ‖((2*probability U v w α-1:ℝ):ℂ)-((2*prediction a b α-1:ℝ):ℂ)‖ ≤
      8*(‖remainder v₀ v‖^2+‖remainder v₁ w‖^2) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sub_sub_sub_cancel_right,
      ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [estimate hu hv hw ho ha hb hα hv₀ hv₁]
  rw [signal,← reference ha hb,add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  linarith only [h 1 (norm_one (α:=ℂ)),h Complex.I Complex.norm_I]

/-- The sign in the angle is the second energy minus the first. -/
theorem orientation (t x y : ℝ) :
    phase (-t*x)*star (phase (-t*y)) = phase (t*(y-x)) := by
  rw [phase_star,← phase_add]
  congr 1
  ring

/-- A relative complex phase has a well-controlled principal argument.
The small-error hypothesis ensures the measured signal is nonzero. -/
theorem circle (h : ‖a-phase x‖ ≤ z) (hz : z < 1) :
    a ≠ 0 ∧ |(a*phase (-x)).arg| ≤ 4*z := by
  constructor
  · intro he
    rw [he,zero_sub,norm_neg,phase_norm] at h
    exact hz.not_ge h
  have hh : phase x*phase (-x) = 1 := by rw [← phase_add,add_neg_cancel];simp [phase]
  refine (argument_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rwa [← hh,← sub_mul,norm_mul,phase_norm,mul_one]

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
