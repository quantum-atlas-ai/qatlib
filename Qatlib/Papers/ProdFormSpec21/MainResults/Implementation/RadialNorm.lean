/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialBase
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform inverse bound along a short chord of the unitary group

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


/-- Complementary weights cancel both linear terms of the Gram matrix. -/
theorem gram (T : Matrix (Fin D) (Fin D) ℂ) (τ : ℝ) :
    (1-τ) • (star (1-τ • T)*(1-τ • T)) +
    τ • (star (1+(1-τ) • T)*(1+(1-τ) • T)) =
      1 + (τ*(1-τ)) • (star T*T) := by
  simp only [star_sub,star_add,star_smul,star_one,star_trivial,sub_mul,mul_sub,add_mul,
    mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  module

/-- No assumption of normality is needed beyond unitarity of the endpoint. -/
theorem metric (hu : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ < 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    star (left W τ)*left W τ =
      1 + (τ*(1-τ)) • (star ((W-1)*left W τ)*((W-1)*left W τ)) := by
  have he : star (right W τ)*right W τ = star (left W τ)*left W τ := by
    rw [right,star_mul,mul_assoc,← mul_assoc (star W),hu.1,one_mul]
  have h := gram ((W-1)*left W τ) τ
  rwa [← left_shift hw hτ,← right_shift hw hτ,he,← add_smul,sub_add_cancel,one_smul] at h

/-- The radius one quarter gives a common rational upper bound for both resolvents. -/
theorem left_bound (hu : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ ≤ 1/4)
    (hτ : τ ∈ Icc (0:ℝ) 1) : ‖left W τ‖ ≤ 16/15 := by
  have hx : ‖(W-1)*left W τ‖ ≤ 1/4 * ‖left W τ‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hy := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hc : τ*(1-τ) ≤ 1/4 := by nlinarith only [sq_nonneg (τ-1/2)]
  have hn : 0 ≤ τ*(1-τ) := mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2)
  have he : ‖left W τ‖ * ‖left W τ‖ ≤ 1+τ*(1-τ)*‖(W-1)*left W τ‖^2 := by
    rw [← CStarRing.norm_star_mul_self,metric hu (by linarith) hτ]
    refine (norm_add_le _ _).trans (add_le_add (l2_norm_one_le (I:=Fin D)) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn,CStarRing.norm_star_mul_self,sq]
  have ht := mul_le_mul hc hy (sq_nonneg _) (by norm_num)
  nlinarith only [he,ht,sq_nonneg (‖left W τ‖-16/15)]

/-- The second transport has the same norm by left multiplication by a unitary. -/
theorem right_bound (hu : W ∈ unitaryGroup _ ℂ) (hw : ‖W-1‖ ≤ 1/4)
    (hτ : τ ∈ Icc (0:ℝ) 1) : ‖right W τ‖ ≤ 16/15 := by
  rw [right,CStarRing.norm_mem_unitary_mul _ hu]
  exact left_bound hu hw hτ

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
