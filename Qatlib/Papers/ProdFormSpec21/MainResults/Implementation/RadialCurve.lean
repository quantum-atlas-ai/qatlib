/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second variation evaluated in the same rotating frame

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


/-- Variation contributed by the two copies of a first derivative. -/
def bend (W X : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) :=
  tangent W (X * right W τ * X) τ

/-- The complete second derivative integrand after transport to a common frame. -/
def curve (W X Y : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) :=
  tangent W Y τ - (2*τ) • bend W X τ

/-- Bound for a repeated tangent direction separated by a transport. -/
theorem middle (hW : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ ≤ 1/4)
    (ht : τ ∈ Icc (0:ℝ) 1) (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖X*right W τ*X‖ ≤ 16/15*‖X‖^2 := by
  have hh := triple_bound (X:=right W τ) (le_refl ‖X‖) (le_refl ‖X‖)
  linarith only [hh,mul_le_mul_of_nonneg_right (right_bound hW hw ht) (sq_nonneg ‖X‖)]

/-- Norm estimate for the second derivative integrand. -/
theorem curve_bound (hW : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ ≤ 1/4)
    (ht : τ ∈ Icc (0:ℝ) 1) (X Y : Matrix (Fin D) (Fin D) ℂ) :
    ‖curve W X Y τ‖ ≤ (16/15)^2*‖Y‖ + 2*(16/15)^3*‖X‖^2 := by
  refine (norm_sub_le _ _).trans (add_le_add (tangent_bound hW hw ht _) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
  have hh : ‖bend W X τ‖ ≤ (16/15)^2*‖X*right W τ*X‖ := tangent_bound hW hw ht _
  linarith only [hh,middle hW hw ht X,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (bend W X τ))]

/-- The three transports in a bend vary with a combined coefficient at most twice
the fourth power of the common bound. -/
theorem bend_change (hU : U ∈ unitaryGroup _ ℂ) (hW : W ∈ unitaryGroup _ ℂ)
    (hu : ‖U-1‖ ≤ 1/4) (hw : ‖W-1‖ ≤ 1/4) (ht : τ ∈ Icc (0:ℝ) 1)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖bend U X τ - bend W X τ‖ ≤ 2*(16/15)^4*‖X‖^2*‖U-W‖ := by
  let Z := X*right U τ*X
  have hd : ‖right U τ-right W τ‖ ≤ (16/15)^2*‖U-W‖ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (transport_change hU hW hu hw ht)
  have he : tangent W Z τ - bend W X τ = tangent W (X*(right U τ-right W τ)*X) τ := by
    simp only [Z,bend,tangent,mul_sub,sub_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (tangent W Z τ) _).trans ?_
  rw [he]
  have hx : ‖bend U X τ - tangent W Z τ‖ ≤ (16/15)^3*‖Z‖*‖U-W‖ :=
    tangent_change hU hW hu hw ht Z
  have hz : ‖Z‖ ≤ 16/15*‖X‖^2 := middle hU hu ht X
  have hy := tangent_bound hW hw ht (X*(right U τ-right W τ)*X)
  have hh := triple_bound (X:=right U τ-right W τ) (le_refl ‖X‖) (le_refl ‖X‖)
  linarith only [hx,hy,hh,mul_le_mul_of_nonneg_right hz (norm_nonneg (U-W)),
    mul_le_mul_of_nonneg_left hd (sq_nonneg ‖X‖)]

/-- A Lipschitz estimate for the whole second derivative integrand. -/
theorem curve_change (hU : U ∈ unitaryGroup _ ℂ) (hW : W ∈ unitaryGroup _ ℂ)
    (hu : ‖U-1‖ ≤ 1/4) (hw : ‖W-1‖ ≤ 1/4) (ht : τ ∈ Icc (0:ℝ) 1)
    (X Y : Matrix (Fin D) (Fin D) ℂ) :
    ‖curve U X Y τ-curve W X Y τ‖ ≤
      ((16/15)^3*‖Y‖+4*(16/15)^4*‖X‖^2)*‖U-W‖ := by
  rw [curve,curve,sub_sub_sub_comm,← smul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
  linarith only [tangent_change hU hW hu hw ht Y,bend_change hU hW hu hw ht X,
    mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (bend U X τ-bend W X τ))]

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
