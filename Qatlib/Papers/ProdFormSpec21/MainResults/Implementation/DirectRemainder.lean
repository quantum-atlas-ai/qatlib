/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Ordered
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Coherence
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LemmaThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Splitting the overlap on the matched line and its orthogonal complement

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


namespace DirectPhase

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}


/-- For unit states the two orthogonal remainders have equal norm. -/
theorem reversed (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖remainder w v‖ = ‖remainder v w‖ := by
  have hh := fidelity_identity hw hv
  rw [norm_inner_symm] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hh.symm.trans (fidelity_identity hv hw))

/-- At a normalized test state a matrix element is bounded by the operator
norm times the norm of the remaining component. -/
theorem cross_bound (hv : ‖v‖ = 1) (A : Matrix (Fin D) (Fin D) ℂ)
    (w : EuclideanSpace ℂ (Fin D)) : ‖⟪v,act A w⟫_ℂ‖ ≤ ‖A‖*‖w‖ := by
  have h := norm_inner_le_norm (𝕜:=ℂ) v (act A w)
  rw [hv,one_mul] at h
  exact h.trans (act_le _ _)

/-- Splitting on the matched line leaves the product of the ordinary operator
error and the orthogonal remainder. -/
theorem first_order (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hu : act U w = b • w) (hp : ⟪v,act V w⟫_ℂ = a * ⟪v,w⟫_ℂ) :
    ‖⟪v,act (U-V) v⟫_ℂ‖ ≤ ‖b-a‖ + ‖U-V‖*‖remainder v w‖ := by
  have hx : ⟪v,act (U-V) w⟫_ℂ = (b-a)*⟪v,w⟫_ℂ := by
    rw [act_sub,inner_sub_right,hu,inner_smul_right,hp,sub_mul]
  have he : ⟪v,act (U-V) v⟫_ℂ =
      ⟪w,v⟫_ℂ * ⟪v,act (U-V) w⟫_ℂ + ⟪v,act (U-V) (remainder w v)⟫_ℂ := by
    rw [remainder,map_sub (act (U-V)),map_smul (act (U-V)),inner_sub_right,inner_smul_right,add_sub_cancel]
  rw [he,hx,← reversed hv hw]
  refine (norm_add_le _ _).trans (add_le_add ?_ (cross_bound hv _ _))
  have ht := norm_inner_le_norm (𝕜:=ℂ) v w
  rw [hv,hw,mul_one] at ht
  rw [norm_mul,norm_mul,norm_inner_symm w v]
  exact (mul_le_of_le_one_left (by positivity) ht).trans
    (mul_le_of_le_one_right (norm_nonneg _) ht)

/-- The phase-adjusted return amplitude differs from one by the magnitude
of the diagonal matrix element of the operator difference. -/
theorem remove_phase (hv : ‖v‖ = 1) (ha : ‖a‖ = 1) (hs : act V v = a • v) :
    ‖⟪act V v,act U v⟫_ℂ-1‖ = ‖⟪v,act (U-V) v⟫_ℂ‖ := by
  have hn : ‖act V v‖ = 1 := by rw [hs,norm_smul,ha,hv,mul_one]
  rw [← self_overlap hn,← inner_sub_right,← act_sub,hs,inner_smul_left,norm_mul,
    RCLike.norm_conj,ha,one_mul]

end DirectPhase

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
