/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialChange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative comparison of transported tangent matrices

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


/-- A product estimate with rational outer bounds. -/
theorem triple_bound (hp : ‖P‖ ≤ p) (hq : ‖Q‖ ≤ q) :
    ‖P*X*Q‖ ≤ p*‖X‖*q :=
  (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg X))) hq (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hp) (norm_nonneg _)))

/-- Both exterior factors are allowed to move. -/
theorem sandwich_change (hp : ‖P‖ ≤ 16/15) (hs : ‖S‖ ≤ 16/15)
    (X : Matrix (Fin D) (Fin D) ℂ) (R Q : Matrix (Fin D) (Fin D) ℂ) :
    ‖R*X*S - P*X*Q‖ ≤ 16/15*‖X‖*(‖R-P‖+‖S-Q‖) := by
  have he : R*X*S - P*X*Q = (R-P)*X*S + P*X*(S-Q) := by
    rw [sub_mul,sub_mul,mul_sub,sub_add_sub_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (triple_bound (le_refl ‖R-P‖) hs) (triple_bound hp (le_refl ‖S-Q‖))).trans_eq ?_)
  ring

/-- The first logarithmic response viewed in coordinates of the rotating frame. -/
def tangent (W X : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) :=
  left W τ * X * right W τ

/-- Uniform norm of a transported tangent vector. -/
theorem tangent_bound (hW : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ ≤ 1/4)
    (ht : τ ∈ Icc (0:ℝ) 1) (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖tangent W X τ‖ ≤ (16/15)^2*‖X‖ :=
  (triple_bound (left_bound hW hw ht) (right_bound hW hw ht)).trans_eq (by ring)

/-- The variation of the transported tangent vector needs three inverse factors. -/
theorem tangent_change (hU : U ∈ unitaryGroup _ ℂ) (hW : W ∈ unitaryGroup _ ℂ)
    (hu : ‖U-1‖ ≤ 1/4) (hw : ‖W-1‖ ≤ 1/4) (ht : τ ∈ Icc (0:ℝ) 1)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖tangent U X τ-tangent W X τ‖ ≤ (16/15)^3*‖X‖*‖U-W‖ := by
  have hh := transport_change hU hW hu hw ht
  refine (sandwich_change (left_bound hW hw ht) (right_bound hU hu ht) X _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

/-- Comparing to the identity does not require a change to the other unitary argument. -/
theorem tangent_first (hW : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ ≤ 1/4)
    (ht : τ ∈ Icc (0:ℝ) 1) (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖tangent W X τ-X‖ ≤ (16/15)^2/4*‖X‖ := by
  have hh : ‖W-1‖ < 1 := by linarith
  have he : ‖left W τ-1‖ + ‖right W τ-1‖ = ‖(W-1)*left W τ‖ := by
    have hl : left W τ-1 = -(τ • ((W-1)*left W τ)) := by
      exact sub_eq_iff_eq_add.mpr ((left_shift hh ht).trans (by abel))
    have hr : right W τ-1 = (1-τ) • ((W-1)*left W τ) := by
      exact sub_eq_iff_eq_add.mpr ((right_shift hh ht).trans (add_comm _ _))
    rw [hl,hr,norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2),← add_mul,add_sub_cancel,one_mul]
  have ho : ‖(1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 16/15 :=
    (l2_norm_one_le (I:=Fin D)).trans (by norm_num)
  have hb := sandwich_change ho (right_bound hW hw ht) X (left W τ) 1
  rw [one_mul,mul_one,he] at hb
  have hx := (norm_mul_le _ _).trans (mul_le_mul hw (left_bound hW hw ht)
    (norm_nonneg _) (by positivity))
  exact hb.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring))

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
