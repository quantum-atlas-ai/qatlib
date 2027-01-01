/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Positive
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The lower spectral edge on a finite complex register

Use the upper variational characterization for the negative
matrix. The number so obtained is an eigenvalue and bounds
the energy of every normalized ket from below.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Pauli

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℂ)

/-- The variational ground energy. -/
def ground := -peak (-(op A))

/-- A Hermitian matrix has a unit eigenket at the ground energy. -/
theorem ground_eigen (ha : A.IsHermitian) :
    ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ op A x = (ground A : ℂ) • x := by
  have hs : IsSelfAdjoint (op A) := by
    unfold op
    rw [IsSelfAdjoint,← map_star,Matrix.star_eq_conjTranspose,ha]
  obtain ⟨x,hx,he⟩ := peak_witness (-(op A))
  have hh := peak_eigen hs.neg hx he
  rw [_root_.neg_apply] at hh
  refine ⟨x,hx,?_⟩
  rw [ground,Complex.ofReal_neg,neg_smul,← hh,neg_neg]

/-- The ground eigenvalue is at most the Rayleigh quotient of
any normalized vector given in the computational basis. -/
theorem ground_le {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ground A ≤ (star v ⬝ᵥ A *ᵥ v).re := by
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hn : ‖x‖ = 1 := by
    have hi : ⟪x,x⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
      exact hv
    have he := congrArg Complex.re hi
    rw [inner_self_eq_norm_sq_to_K] at he
    norm_cast at he
    change ‖x‖^2 = 1 at he
    nlinarith only [he,norm_nonneg x]
  have he : energy (op A) x = (star v ⬝ᵥ A *ᵥ v).re := by
    change RCLike.re ⟪op A x,x⟫_ℂ = _
    unfold op
    rw [inner_re_symm,EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,dotProduct_comm]
    rfl
  have hh := energy_le (-(op A)) hn
  rw [show energy (-(op A)) x = -energy (op A) x by
    rw [energy,energy,_root_.neg_apply,inner_neg_left,Complex.neg_re],he] at hh
  exact neg_le.mp hh

end Qatlib.Papers.QAOACSP16.MainResults.Pauli
