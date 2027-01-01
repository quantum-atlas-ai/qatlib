/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RobustSignals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nonzero robust phase bias with vanishing unmatched probabilities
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
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Plain Z evolution has the correct signed phase
difference on the interior branch used here. -/
theorem reference_angle (ht : 0 < t) (hp : 2*t < Real.pi/2) :
    robustAngle (HamiltonianEvolution pauliZ t) = -(2*t) := by
  have he : rotatedEvolution 0 t = HamiltonianEvolution pauliZ t := by
    simp [rotatedEvolution]
  rw [← he,robust_angle,mul_zero,Real.cos_zero,mul_one,neg_div,
    ← Real.tan_eq_sin_div_cos,← Real.tan_neg]
  exact Real.arctan_tan (by linarith only [hp]) (by linarith only [ht,Real.pi_pos])

/-- A nonzero step biases the actual robust phase estimate.
Both arctangents stay on the same regular branch and the
denominator is strictly positive. -/
theorem robust_bias (ht : 0 < t) (hp : 2*t < Real.pi/2) (hδ : 0 < δ) (hd : δ ≤ t) :
    0 < 2*‖response (rotatedEvolution δ t) 1‖^2-1 ∧
      robustAngle (HamiltonianEvolution pauliZ t) < robustAngle (rotatedEvolution δ t) := by
  have hc : 0 < Real.cos (2*t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [ht,Real.pi_pos],hp⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2*t)
    (by linarith only [hp,Real.pi_pos])
  have ha : Real.cos (2*δ) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (by linarith only [hd,hp,Real.pi_pos]) (by positivity)
  have he : rotatedEvolution 0 t = HamiltonianEvolution pauliZ t := by
    simp [rotatedEvolution]
  rw [(robust_signals δ t).1,← he,robust_angle,robust_angle,mul_zero,Real.cos_zero]
  exact ⟨hc,Real.arctan_strictMono (div_lt_div_of_pos_right
    (mul_lt_mul_of_neg_left ha (neg_neg_of_pos hs)) hc)⟩

/-- Each unmatched probability in this example vanishes
at least quadratically in the subdivision time. -/
theorem robust_mismatch (hδ : 0 < δ) (i : Fin 2) :
    1-‖⟪computational i,conjugateBasis δ i⟫_ℂ‖^2 ≤ δ^2 := by
  have hx : pauliX.IsHermitian := pauliX_conjTranspose
  have he := identity_distance hx hδ.le
  have hu := (computational.orthonormal.1 i)
  have hv := (conjugateBasis δ).orthonormal.1 i
  rw [fidelity_identity hu hv]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (remainder_le hu _).trans ?_
  have ha := act_le (HamiltonianEvolution pauliX δ-1) (computational i)
  rw [act_sub,act_one,hu,mul_one] at ha
  exact ha.trans (he.trans (mul_le_of_le_one_right hδ.le (l2_norm_unitary_le_one pauliX_unitary)))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
