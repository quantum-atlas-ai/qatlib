/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EchoList
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Retaining the leading coefficient when bounding every principal energy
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

/-- The unit-circle chord differs from its angle in absolute
value by at most the cubic remainder on the lower side. -/
theorem chord_cubic (x : ℝ) :
    |x| - |x|^3/24 ≤ ‖phase x - 1‖ := by
  have hh := (abs_le.mp (Real.abs_sub_sin_le (x/2))).2
  have hh' := (abs_le.mp (Real.abs_sub_sin_le (x/2))).1
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh hh'
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    show ‖2*Real.sin (x/2)‖ = 2*|Real.sin (x/2)| by simp]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at hh ⊢
    linarith only [hh,le_abs_self (Real.sin (x/2))]
  rw [abs_of_nonpos hx] at hh' ⊢
  linarith only [hh',neg_le_abs (Real.sin (x/2))]

/-- A small actual unitary displacement constrains every
eigenvalue of its principal generator. The estimate retains
the linear chord coefficient without a constant-factor loss. -/
theorem principal_chord_bound (he : Effective U F δ) (hδ : 0 < δ)
    (hU : ‖U-1‖ ≤ δ) (hf : Energies F e u) (j : Fin D) :
    δ*|u j| - 3*δ^3 ≤ ‖U-1‖ := by
  have hv : |u j| ≤ 4 := (hf.bounded _).trans
    ((he.norm_le hδ).trans ((div_le_iff₀ hδ).mpr (by linarith only [hU])))
  have hh := mul_le_mul_of_nonneg_left hv hδ.le
  have hr := pow_le_pow_left₀ (by positivity : 0 ≤ δ*|u j|) hh 3
  have hd := hf.evolution δ
  rw [he.2.1] at hd
  have hp := (chord_cubic (-δ*u j)).trans (eigen_distance hd j)
  rw [abs_mul,abs_neg,abs_of_pos hδ] at hp
  linarith only [hp,hr,(show 0 ≤ δ^3 by positivity)]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
