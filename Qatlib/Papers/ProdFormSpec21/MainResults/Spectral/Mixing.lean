/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Isospectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive weight on the unmatched energy despite the unchanged spectrum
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

/-- The two unnormalized X eigenvectors acquire opposite
phases under an actual X pulse. -/
theorem x_eigenstates (δ : ℝ) :
    let U := act (HamiltonianEvolution pauliX δ)
    let v := computational 0
    let w := computational 1
    U (v+w) = phase (-δ) • (v+w) ∧ U (v-w) = phase δ • (v-w) := by
  have ha : act pauliX (computational 0+computational 1) =
      ((1:ℝ):ℂ) • (computational 0+computational 1) := by
    rw [map_add,x_interchange.1,x_interchange.2,Complex.ofReal_one,one_smul,add_comm]
  have hb : act pauliX (computational 0-computational 1) =
      ((-1:ℝ):ℂ) • (computational 0-computational 1) := by
    rw [map_sub,x_interchange.1,x_interchange.2,Complex.ofReal_neg,Complex.ofReal_one,
      neg_one_smul,neg_sub]
  exact ⟨by simpa only [mul_one] using eigenphase ha δ,
    by simpa only [mul_neg,mul_one,neg_neg] using eigenphase hb δ⟩

/-- The outer X rotations transfer strictly positive
weight to the other effective eigenline at every small
positive step. -/
theorem mixing_weight (hδ : 0 < δ) (hπ : δ < Real.pi) :
    0 < ‖⟪conjugateBasis δ 1,computational 0⟫_ℂ‖^2 := by
  rw [norm_inner_symm]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  change ⟪computational 0,act (HamiltonianEvolution pauliX δ) (computational 1)⟫_ℂ = 0 at hz
  obtain ⟨ha,hb⟩ := x_eigenstates δ
  have hx := congrArg (fun v => ⟪computational 0,v⟫_ℂ) ha
  have hy := congrArg (fun v => ⟪computational 0,v⟫_ℂ) hb
  have h₁ := computational.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide)
  have h₀ := self_overlap (computational.orthonormal.1 0)
  simp only [map_add,map_sub,inner_add_right,inner_sub_right,hz,h₀,h₁,
    inner_smul_right,add_zero,sub_zero,mul_one] at hx hy
  have he := congrArg Complex.arg (hx.symm.trans hy)
  rw [phase_principal (by rwa [abs_neg,abs_of_pos hδ] : |-δ| < Real.pi),
    phase_principal (by rwa [abs_of_pos hδ] : |δ| < Real.pi)] at he
  linarith only [he,hδ]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
