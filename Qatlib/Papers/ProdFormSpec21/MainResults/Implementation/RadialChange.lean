/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Changes of the two transports along a short chord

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


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- Exact difference of two left transports. -/
theorem left_sub (hu : ‖U-1‖ < 1) (hw : ‖W-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    left U τ - left W τ = (-τ) • (left U τ * (U-W) * left W τ) := by
  have he : chord W τ - chord U τ = (-τ) • (U-W) := by
    rw [chord,chord,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right,
      neg_smul,← smul_neg,neg_sub]
  calc
    _ = left U τ * (chord W τ - chord U τ) * left W τ := by
      rw [mul_sub,sub_mul,mul_assoc,chord_left hw hτ,mul_one,left_chord hu hτ,one_mul]
    _ = _ := by rw [he,Matrix.mul_smul,Matrix.smul_mul]

/-- Weighted average of the transports. -/
theorem average (hu : ‖U-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    1 - τ • right U τ = (1-τ) • left U τ := by
  have hh := chord_left hu hτ
  rw [chord,add_mul,one_mul,Matrix.smul_mul,sub_mul,one_mul,smul_sub] at hh
  rw [sub_smul,one_smul,right]
  exact sub_eq_of_eq_add (by rw [← hh]; abel)

/-- In the right transport the variation comes with the complementary weight. -/
theorem right_sub (hu : ‖U-1‖ < 1) (hw : ‖W-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    right U τ - right W τ = (1-τ) • (left U τ * (U-W) * left W τ) := by
  calc
    _ = U*(left U τ-left W τ)+(U-W)*left W τ := by
      rw [right,right,mul_sub,sub_mul,sub_add_sub_cancel]
    _ = (1-τ • right U τ)*((U-W)*left W τ) := by
      rw [left_sub hu hw hτ,neg_smul,mul_neg,Matrix.mul_smul,neg_add_eq_sub,sub_mul 1,one_mul,
        Matrix.smul_mul,right]
      simp only [mul_assoc]
    _ = _ := by rw [average hu hτ,Matrix.smul_mul,mul_assoc]

/-- The two Lipschitz bounds together use just one copy of the inverse-square factor. -/
theorem transport_change (hU : U ∈ unitaryGroup _ ℂ) (hW : W ∈ unitaryGroup _ ℂ)
    (hu : ‖U-1‖ ≤ 1/4) (hw : ‖W-1‖ ≤ 1/4) (hτ : τ ∈ Icc (0:ℝ) 1) :
    ‖left U τ - left W τ‖ + ‖right U τ - right W τ‖ ≤ (16/15)^2*‖U-W‖ := by
  have hu' : ‖U-1‖ < 1 := by linarith
  have hw' : ‖W-1‖ < 1 := by linarith
  rw [left_sub hu' hw' hτ,right_sub hu' hw' hτ,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_neg,abs_of_nonneg hτ.1,abs_of_nonneg (sub_nonneg.mpr hτ.2),
    ← add_mul,add_sub_cancel,one_mul]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (norm_mul_le _ _) (left_bound hW hw hτ) (norm_nonneg _)
    (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_right (left_bound hU hu hτ) (norm_nonneg (U-W))
  linarith only [hh]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
