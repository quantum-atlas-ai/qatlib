/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinResponse.Modes
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Recovering a cosine from the returning component of one coherence
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinResponse

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler

variable {D m : ℕ} {S : Spec D m} {X Y P : Operator D} {a b r : ℝ}

/-- Return coefficient in the original computational basis. -/
def amplitude (a r : ℝ) : ℂ :=
  (((2*r)⁻¹:ℝ):ℂ) * (Complex.exp (-(r:ℂ)*Complex.I) * ((r:ℂ)+a)
    + Complex.exp ((r:ℂ)*Complex.I) * ((r:ℂ)-a))

theorem real_part (a : ℝ) (hr : 0 < r) : (amplitude a r).re = Real.cos r := by
  rw [amplitude,←Complex.ofReal_neg]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Real.cos_neg,mul_zero,zero_mul,zero_add,sub_zero]
  field_simp
  ring

/-- Projecting onto the initial spin state keeps the returning
component, whose real part depends only on the eigenfrequency. -/
theorem project (hj : ∀ i, S.jump i = 0) (hx : X*S.ham = 0)
    (h : S.ham*(S.ham*X) = (r:ℂ)^2 • X) (hr : 0 < r)
    (hp : P*X = X) (ha : P*(S.ham*X) = (a:ℂ) • X) :
    P*(S.flow 1 zero_le_one X) = amplitude a r • X := by
  let U := (r:ℂ) • X + S.ham*X
  let V := (r:ℂ) • X - S.ham*X
  have he : U+V = ((2*r:ℝ):ℂ) • X := by
    unfold U V
    push_cast
    module
  have hX : X = (((2*r)⁻¹:ℝ):ℂ) • (U+V) := by
    rw [he,smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ (by positivity),
      Complex.ofReal_one,one_smul]
  obtain ⟨hu,hv⟩ := pair hj hx h
  refine Eq.trans (congrArg (fun T => P*(S.flow 1 zero_le_one T)) hX) ?_
  dsimp only [U,V]
  rw [map_smul,map_add,hu,hv,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,hp,ha,amplitude]
  module

end Qatlib.Papers.LindbladSim16.MainResults.SpinResponse
