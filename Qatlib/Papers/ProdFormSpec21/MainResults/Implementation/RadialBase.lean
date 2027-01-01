/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.AdiabaticBudget
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RegularEffective
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The inverse on the chord from the identity to a short unitary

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


/-- The chord at parameter τ. -/
def chord (W : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) := 1 + τ • (W-1)

/-- Inverse of the chord. All analytic uses are on the invertible set. -/
def left (W : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) := Ring.inverse (chord W τ)

/-- Transport from the other end of the chord. -/
def right (W : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) := W * left W τ

/-- The segment lies strictly inside the Neumann ball when its endpoint does. -/
theorem invertible (hw : ‖W-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) : IsUnit (chord W τ) := by
  have hn : ‖-(τ • (W-1))‖ < 1 := by
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hτ.2) hw
  have hh : IsUnit (1 - -(τ • (W-1))) := (Units.oneSub _ hn).isUnit
  rwa [sub_neg_eq_add] at hh

/-- Left inverse relation in matrix form. -/
theorem left_chord (hw : ‖W-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    left W τ * chord W τ = 1 := Ring.inverse_mul_cancel _ (invertible hw hτ)

/-- Right inverse relation in matrix form. -/
theorem chord_left (hw : ‖W-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    chord W τ * left W τ = 1 := Ring.mul_inverse_cancel _ (invertible hw hτ)

/-- An intertwining relation is preserved by inverses of the chords. -/
theorem transfer (hu : ‖U-1‖ < 1) (hw : ‖W-1‖ < 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) (he : U * V = V * W) : left U τ * V = V * left W τ := by
  have hc : chord U τ * V = V * chord W τ := by
    simp only [chord,add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      sub_mul,mul_sub,he]
  calc
    _ = left U τ * (V * chord W τ) * left W τ := by
      rw [mul_assoc, mul_assoc,chord_left hw hτ,mul_one]
    _ = _ := by rw [← hc,← mul_assoc,left_chord hu hτ,one_mul]

/-- The first transport differs from identity by τ times the common increment. -/
theorem left_shift (hw : ‖W-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    left W τ = 1 - τ • ((W-1)*left W τ) := by
  apply eq_sub_of_add_eq
  simpa only [chord,add_mul,one_mul,Matrix.smul_mul] using chord_left hw hτ

/-- The other transport differs from identity by the complementary fraction. -/
theorem right_shift (hw : ‖W-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    right W τ = 1 + (1-τ) • ((W-1)*left W τ) := by
  have hx : right W τ = left W τ + (W-1)*left W τ := by
    rw [right,sub_mul,one_mul,add_sub_cancel]
  rw [hx,sub_smul,one_smul,← add_sub_assoc,add_sub_right_comm,← left_shift hw hτ]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
