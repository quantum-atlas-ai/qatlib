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
# The signed reduction in a repeated one-site echo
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

/-- The exact echo distance is the ordinary Z-pulse distance
times the magnitude of the cosine of the accumulated X angle. -/
theorem echo_distance (r : ℕ) (δ : ℝ) :
    ‖productStep δ (echoList r) - 1‖ =
      |Real.cos (r*δ)| * ‖HamiltonianEvolution pauliZ δ - 1‖ := by
  let x := r*δ
  let y := δ/2
  let f := HamiltonianEvolution pauliX
  let g := HamiltonianEvolution pauliZ
  have he : productStep δ (echoList r) - 1 =
      (f x * g y - g (-y) * f x) * f (-x) * g y := by
    rw [sub_mul,sub_mul,Matrix.mul_assoc (g (-y)) (f x),echo_step]
    have hi : f x*f (-x) = 1 := by
      rw [show f x*f (-x) = f (x+ -x) from (hamiltonianEvolution_add _ _ _).symm]
      simp [f]
    rw [hi,mul_one,show g (-y)*g y = 1 from hamiltonianEvolution_neg _ _]
  have hu (s : ℝ) : f s ∈ unitaryGroup (Fin 2) ℂ :=
    hamiltonianEvolution_unitary (show pauliX.IsHermitian from pauliX_conjTranspose) _
  have hv (s : ℝ) : g s ∈ unitaryGroup (Fin 2) ℂ :=
    hamiltonianEvolution_unitary (show pauliZ.IsHermitian from pauliZ_conjTranspose) _
  have hh : (g y-g (-y))*g y = g δ-1 := by
    rw [sub_mul,show g (-y)*g y = 1 from hamiltonianEvolution_neg _ _,
      show g y*g y = g (y+y) from (hamiltonianEvolution_add _ _ _).symm,
      show y+y = δ by unfold y;ring]
  rw [he,CStarRing.norm_mul_mem_unitary _ (hv y),CStarRing.norm_mul_mem_unitary _ (hu (-x))]
  rw [show f x * g y - g (-y) * f x = (Real.cos x:ℂ) • (g y-g (-y)) from echo_difference _ _,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,← CStarRing.norm_mul_mem_unitary (g y-g (-y))
      (hv y),hh]

/-- Uniform upper bound on the actual echo distance in the
small-angle range, retaining the second-order cosine loss. -/
theorem echo_loss (hδ : 0 < δ) (hr : (m:ℝ)*δ ≤ 1) :
    ‖productStep δ (echoList m) - 1‖ ≤ (1-((m:ℝ)*δ)^2/8)*δ := by
  have ha : 0 ≤ m*δ := by positivity
  have hp : (m:ℝ)*δ ≤ Real.pi/2 := by linarith only [hr,Real.pi_gt_three]
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha,Real.pi_pos],hp⟩
  have hh := Real.cos_le_one_sub_mul_cos_sq
    (by rw [abs_of_nonneg ha];linarith only [hp,Real.pi_pos] : |(m:ℝ)*δ| ≤ Real.pi)
  have hj : (1:ℝ)/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Real.pi_lt_four,Real.pi_pos]
  have hu := identity_distance (show pauliZ.IsHermitian from pauliZ_conjTranspose) hδ.le
  rw [CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary,mul_one] at hu
  rw [echo_distance,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left hu hc).trans (mul_le_mul_of_nonneg_right ?_ hδ.le)
  linarith only [hh,mul_le_mul_of_nonneg_right hj (sq_nonneg (m*δ))]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
