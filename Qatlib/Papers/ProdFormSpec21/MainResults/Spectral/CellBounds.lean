/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SignedCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform cell estimates for a drive between Hermitian contractions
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


/-- Appending a unitary pulse adds at most its distance from the identity. -/
theorem append_distance (hu : U ∈ unitaryGroup (Fin D) ℂ) (V : Matrix (Fin D) (Fin D) ℂ) :
    ‖U*V-1‖ ≤ ‖U-1‖ + ‖V-1‖ := by
  have he : U*V-1 = U-1 + U*(V-1) := by rw [mul_sub,mul_one];abel
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [CStarRing.norm_mem_unitary_mul _ hu])

/-- For Hermitian contractions each of the two cells has distance at
most δ from the identity, uniformly over the entire drive. -/
theorem cell_distances (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖HamiltonianEvolution (drive F G s) δ - 1‖ ≤ δ ∧
    ‖pulse F G δ (δ*s)-1‖ ≤ δ := by
  have hw := weighted_norms ha hb hs hs'
  have hl := hf.smul (show IsSelfAdjoint (1-s) from rfl)
  have hr := hg.smul (show IsSelfAdjoint s from rfl)
  constructor
  · rw [drive_weights]
    exact (identity_distance (hl.add hr) hδ).trans
      (mul_le_of_le_one_right hδ ((norm_add_le _ _).trans hw))
  rw [weighted_pulse]
  refine (append_distance (hamiltonianEvolution_unitary hl δ) _).trans
    ((add_le_add (identity_distance hl hδ) (identity_distance hr hδ)).trans ?_)
  rw [← mul_add]
  exact mul_le_of_le_one_right hδ hw

/-- Uniform quadratic bound for the actual cell difference at a
parameter in the interpolation interval. -/
theorem cell_error (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (δ : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖pulse F G δ (δ*s) - HamiltonianEvolution (drive F G s) δ‖ ≤ δ^2 := by
  rw [weighted_pulse,drive_weights]
  have hl := hf.smul (show IsSelfAdjoint (1-s) from rfl)
  have hr := hg.smul (show IsSelfAdjoint s from rfl)
  exact (pair_first hl hr δ).trans ((mul_le_mul_of_nonneg_left
    (weighted_bracket_bound ha hb hs hs') (by positivity : 0 ≤ δ^2/2)).trans_eq (by ring))

/-- The leading signed discrepancy is the same commutator in every
cell with a nonnegative scalar coefficient. The residual is cubic. -/
theorem signed_cell_error (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖pulse F G δ (δ*s) - HamiltonianEvolution (drive F G s) δ +
      cellWeight δ s • pfComm F G‖ ≤ 6*δ^3 := by
  have hl := hf.smul (show IsSelfAdjoint (1-s) from rfl)
  have hr := hg.smul (show IsSelfAdjoint s from rfl)
  have h := pair_bound hl hr hδ
  rw [pairRest] at h
  rw [weighted_pulse,drive_weights,cellWeight,mul_smul,← weighted_bracket]
  refine h.trans ?_
  have h' := mul_le_mul (weighted_norms ha hb hs hs') (weighted_bracket_bound ha hb hs hs')
    (norm_nonneg _) (by norm_num)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 3*δ^3)).trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
