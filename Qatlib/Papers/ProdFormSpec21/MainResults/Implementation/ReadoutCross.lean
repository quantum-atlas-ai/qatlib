/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation of the two off-diagonal amplitude contributions in the probability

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


/-- Rotate the orthogonality identity into the real part needed for the measurement. -/
theorem twist (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (v w r₀ r₁ : EuclideanSpace ℂ (Fin D)) :
    (⟪b • v,r₁⟫_ℂ + ⟪a • w,r₀⟫_ℂ).re =
      (a*(starRingEnd ℂ) b * (⟪a • v,r₁⟫_ℂ+⟪r₀,b • w⟫_ℂ)).re := by
  have he : a*(starRingEnd ℂ) b * (⟪a • v,r₁⟫_ℂ+⟪r₀,b • w⟫_ℂ) =
      ⟪b • v,r₁⟫_ℂ+⟪r₀,a • w⟫_ℂ := by
    simp only [inner_smul_left,inner_smul_right]
    calc
      _ = (a*(starRingEnd ℂ) a)*((starRingEnd ℂ) b * ⟪v,r₁⟫_ℂ) +
          (b*(starRingEnd ℂ) b)*(a * ⟪r₀,w⟫_ℂ) := by ring
      _ = _ := by rw [unit ha,unit hb,one_mul,one_mul]
  rw [he,Complex.add_re,Complex.add_re]
  have hh := congrArg Complex.re (inner_conj_symm r₀ (a • w))
  simp only [Complex.conj_re] at hh
  linarith

/-- Interchanging the two coefficients isolates both diagonal residuals and the
mixed term controlled by orthogonality. -/
theorem expand (hα : ‖α‖ = 1) (v w r₀ r₁ : EuclideanSpace ℂ (Fin D)) (a b : ℂ) :
    ⟪(α*b) • v + a • w, r₀ + α • r₁⟫_ℂ =
      ⟪(α*b) • v,r₀⟫_ℂ + α * ⟪a • w,r₁⟫_ℂ +
      (⟪b • v,r₁⟫_ℂ+⟪a • w,r₀⟫_ℂ) := by
  have he : ⟪(α*b) • v,α • r₁⟫_ℂ = ⟪b • v,r₁⟫_ℂ := by
    rw [mul_smul,inner_smul_right,inner_smul_left,← mul_assoc,unit hα,one_mul]
  simp only [inner_add_left,inner_add_right,he]
  rw [inner_smul_right]
  ring

/-- A probability uses the real part of the crossed term. This quantity, unlike
the individual amplitudes, is quadratic in the component errors. -/
theorem mixed (hu : U ∈ unitaryGroup _ ℂ) (hv : ⟪v,w⟫_ℂ=0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |(⟪b • v,residue U b w⟫_ℂ + ⟪a • w,residue U a v⟫_ℂ).re| ≤
      ‖residue U a v‖*‖residue U b w‖ := by
  rw [twist ha hb,off_diagonal hu hv]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,ha,RCLike.norm_conj,hb,one_mul,one_mul,norm_neg]
  exact norm_inner_le_norm _ _

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
