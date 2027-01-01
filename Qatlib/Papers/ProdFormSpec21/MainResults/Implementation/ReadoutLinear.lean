/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The linear and quadratic contributions in the measured probability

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


namespace Readout

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {α β γ η ξ : ℂ}
variable {v₀ v₁ w₀ w₁ r₀ r₁ : EuclideanSpace ℂ (Fin D)}
variable {j k₀ k₁ : Fin D}


/-- The linear probability contribution is controlled by the two diagonal defects
and the product of the errors from the two inputs. -/
theorem linear (hu : U ∈ unitaryGroup _ ℂ) (ho : ⟪v,w⟫_ℂ = 0)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hα : ‖α‖ = 1) :
    |(⟪(α*b) • v+a • w,residue U a v+α • residue U b w⟫_ℂ).re| ≤
      ‖⟪v,residue U a v⟫_ℂ‖ + ‖⟪w,residue U b w⟫_ℂ‖ +
      ‖residue U a v‖*‖residue U b w‖ := by
  rw [expand hα,Complex.add_re]
  refine (abs_add_le _ _).trans (add_le_add ?_ (mixed hu ho ha hb))
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans_eq ?_)
  rw [inner_smul_left,inner_smul_left,norm_mul,norm_mul α,norm_mul,RCLike.norm_conj,
    RCLike.norm_conj,norm_mul,hα,ha,hb,one_mul,one_mul,one_mul,one_mul]

/-- The combined residual is bounded by the separate component errors. -/
theorem combined (ha : ‖α‖ = 1) (hx : ‖r₀‖ ≤ 2*x) (hy : ‖r₁‖ ≤ 2*y) :
    ‖r₀+α • r₁‖^2 ≤ 8*(x^2+y^2) ∧ ‖r₀‖*‖r₁‖ ≤ 2*(x^2+y^2) := by
  have h := norm_add_le r₀ (α • r₁)
  rw [norm_smul,ha,one_mul] at h
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h₂ := sq_nonneg (‖r₀‖-‖r₁‖)
  exact ⟨by linarith only [h₀,h₁,h₂,pow_le_pow_left₀ (norm_nonneg _) h 2],
    by linarith only [h₀,h₁,h₂]⟩

/-- Exact probability expansion for equal-norm ideal and actual output states. -/
theorem expansion (m z r : EuclideanSpace ℂ (Fin D)) (he : ‖z+r‖^2 = ‖z‖^2) :
    ‖⟪m,z+r⟫_ℂ‖^2-‖⟪m,z⟫_ℂ‖^2 =
      (‖⟪m,r⟫_ℂ‖^2-‖r‖^2)+2*(⟪⟪m,z⟫_ℂ • m-z,r⟫_ℂ).re := by
  rw [@norm_add_sq ℂ _ _ _ _] at he
  rw [inner_add_right,@norm_add_sq ℂ _ _ _ _,inner_sub_left,inner_smul_left]
  rw [RCLike.inner_apply',Complex.sub_re]
  have hr (z : ℂ) : RCLike.re z = z.re := rfl
  simp only [hr] at he ⊢
  linarith only [he]

/-- The signed quadratic contribution has absolute value at most the squared residual. -/
theorem quadratic (hm : ‖v‖^2 = 2) (r : EuclideanSpace ℂ (Fin D)) :
    |‖⟪v,r⟫_ℂ‖^2-‖r‖^2| ≤ ‖r‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) v r) 2
  rw [mul_pow,hm] at h
  rw [abs_le]
  constructor <;> linarith only [h,sq_nonneg ‖⟪v,r⟫_ℂ‖]

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
