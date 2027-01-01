/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Angles
public import Qatlib.Papers.ProdFormSpec21.MainResults.EigenstateDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual fidelity loss, principal phase and orthogonal residual
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open scoped InnerProductSpace
variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
variable {u v w z : E₀} {a : ℂ}

/-- Orthogonal remainder after removing the component on u. -/
def remainder (u v : E₀) := v - ⟪u,v⟫_ℂ • u

/-- Unit vectors have a unit self-overlap. -/
theorem self_overlap (hu : ‖u‖ = 1) : ⟪u,u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,hu]
  norm_num

/-- The squared residual is the paper's fidelity loss. -/
theorem fidelity_identity (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - ‖⟪u,v⟫_ℂ‖^2 = ‖remainder u v‖^2 := by
  have hh := (orthogonal_residual_decomposition u v hu).2.2
  rw [hv,one_pow] at hh
  exact sub_eq_of_eq_add' hh

/-- A global phase on the target leaves the orthogonal
remainder itself unchanged. -/
theorem remainder_phase (ha : ‖a‖ = 1) (u v : E₀) :
    remainder (a • u) v = remainder u v := by
  have h : star a * a = 1 := by
    rw [RCLike.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,ha]
    norm_num
  rw [remainder,remainder,inner_smul_left,starRingEnd_apply,← mul_smul,
    mul_right_comm,h,one_mul]

/-- Orthogonal error can only decrease when the complex
coefficient of the unit target vector is optimized. -/
theorem remainder_le (hu : ‖u‖ = 1) (v : E₀) :
    ‖remainder u v‖ ≤ ‖v-u‖ := by
  have hh := (orthogonal_residual_decomposition u (v-u) hu).2.2
  rw [inner_sub_right,self_overlap hu,sub_smul,one_smul,
    show v-u-(⟪u,v⟫_ℂ • u-u) = remainder u v by unfold remainder;abel] at hh
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq hh.symm) (norm_nonneg _)

/-- The ordinary vector error controls the absolute
principal phase of the overlap at every accuracy. -/
theorem phase_le (hu : ‖u‖ = 1) (v : E₀) :
    |Complex.arg ⟪u,v⟫_ℂ| ≤ 4*‖v-u‖ := by
  refine (argument_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hh := norm_inner_le_norm (𝕜 := ℂ) u (v-u)
  rwa [inner_sub_right,self_overlap hu,hu,one_mul] at hh

/-- The polar coefficient has exactly the amplitude and
principal argument used in the paper. -/
theorem polar (a : ℂ) :
    a = (Real.sqrt (1 - (1 - ‖a‖^2)):ℂ) * phase a.arg := by
  rw [sub_sub_cancel,Real.sqrt_sq (norm_nonneg _),phase,mul_comm Complex.I,
    Complex.norm_mul_exp_arg_mul_I]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
