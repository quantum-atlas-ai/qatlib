/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Ordered
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Output
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Euclidean error identity and both inequalities of equation (7)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- Exact squared vector error (45) in polar coordinates,
including zero overlap under the principal argument convention. -/
theorem error_identity (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    let f := 1 - ‖⟪v,w⟫_ℂ‖^2
    let θ := Complex.arg ⟪v,w⟫_ℂ
    ‖w-v‖^2 = 2-2*Real.sqrt (1-f)*Real.cos θ := by
  dsimp only
  rw [sub_sub_cancel,Real.sqrt_sq (norm_nonneg _),norm_sub_rev]
  have he := @norm_sub_sq ℂ _ _ _ _ v w
  rw [hv,hw] at he
  change ‖v-w‖^2 = 1^2 - 2 * (⟪v,w⟫_ℂ).re + 1^2 at he
  rw [← Complex.norm_mul_cos_arg] at he
  linarith only [he]

/-- Error split into the radial overlap loss and a
unit-circle chord weighted by the overlap magnitude. -/
theorem radial_identity (a : ℂ) :
    2-2*a.re = 2*(1-‖a‖)+‖a‖*‖phase a.arg-1‖^2 := by
  have he : (‖a‖:ℂ)*phase a.arg = a := by
    rw [phase,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]
  have hr := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (phase_norm _)]
  linarith only [hr]

/-- Scalar comparison behind (7) for an overlap sufficiently
close to one. No separate assumption on its phase is needed. -/
theorem radial_bound (ha : ‖a‖ ≤ 1) (hb : 3/4 ≤ a.re) :
    (1-‖a‖^2)+a.arg^2/4 ≤ 2-2*a.re ∧ 2-2*a.re ≤ 2*(1-‖a‖^2)+a.arg^2 := by
  have hc := hb.trans (Complex.re_le_norm a)
  have hl := pow_le_pow_left₀ (abs_nonneg _) (principal_chord (Complex.abs_arg_le_pi a)) 2
  rw [sq_abs] at hl
  have hu := phase_lipschitz a.arg 0
  rw [sub_zero,show phase 0 = 1 by simp [phase]] at hu
  have hx := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [sq_abs] at hx
  rw [radial_identity]
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖phase a.arg-1‖),
      sq_nonneg (1-‖a‖),sq_nonneg ‖phase a.arg-1‖]
  linarith only [hx,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖phase a.arg-1‖),
    mul_le_mul_of_nonneg_left ha (norm_nonneg a)]

/-- Equation (7), proved for the weaker condition on the
actual vector error, in place of a worst-case operator
distance assumption. -/
theorem euclidean_error (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (he : ‖w-v‖ ≤ 1/Real.sqrt 2) :
    let f := 1 - ‖⟪v,w⟫_ℂ‖^2
    let θ := Complex.arg ⟪v,w⟫_ℂ
    f + θ^2/4 ≤ ‖w-v‖^2 ∧ ‖w-v‖^2 ≤ 2*f+θ^2 := by
  have hx := error_identity hv hw
  dsimp only at hx ⊢
  rw [sub_sub_cancel,Real.sqrt_sq (norm_nonneg _),mul_assoc,Complex.norm_mul_cos_arg] at hx
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [div_pow,Real.sq_sqrt (by norm_num)] at h₁
  have ha := norm_inner_le_norm (𝕜 := ℂ) v w
  rw [hv,hw,mul_one] at ha
  rw [hx]
  exact radial_bound ha (by linarith only [hx,h₁])

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
