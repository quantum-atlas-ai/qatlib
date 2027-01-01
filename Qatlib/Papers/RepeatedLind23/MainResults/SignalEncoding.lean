/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalLabels

@[expose] public section

/-!
# Encoding the complete collision Hamiltonian

This construction keeps one coefficient for each of the four terms
per original label in the ladder expansion. Distinct coefficients in the
adjoint sum use the corresponding adjoint index.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU

variable {D L K : ℕ}

private theorem distribute {n : ℕ} (a : Fin n → Operator D) (B : Operator 2) :
    ((∑ j, a j) ⊗ₖ B) = ∑ j, a j ⊗ₖ B := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

private theorem ladder (m : ℕ) (a : Terms D L) (v : Terms D K) (ω τ : ℝ) (j : Fin K) :
    (∑ d : Bool, ∑ b : Bool, weight m a v ω τ (.inr (.inr (j,d,b))) •
      branch a v (.inr (.inr (j,d,b)))) =
      (Real.sqrt τ : ℂ)⁻¹ • (((v.coeff j • v.gate j) ⊗ₖ lowerᴴ) +
        ((v.coeff j • v.gate j)ᴴ ⊗ₖ lower)) := by
  simp only [Fintype.sum_bool, weight, branch, Bool.false_eq_true, ite_true, ite_false,
    ladder_half, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, star_div₀,
    star_one, star_ofNat, Complex.star_def, Complex.conj_I, pauliX_conjTranspose,
    pauliY_conjTranspose, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_add]
  module

theorem hamiltonian (m : ℕ) (a : Terms D L) (v : Terms D K) (ω τ : ℝ) :
    (∑ j, weight m a v ω τ j • branch a v j) =
      limiting (share m a.op) v.op ω τ := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, ladder]
  simp only [weight, branch, limiting, joint, free, share, interaction, Terms.op, energy,
    Matrix.conjTranspose_sum, Matrix.smul_kronecker, Matrix.kronecker_smul, distribute,
    Finset.sum_add_distrib, Finset.smul_sum, smul_add, Complex.ofReal_inv, smul_smul]
  abel

/-- The bath label is also the fiducial label for PREPARE. -/
def start (L K : ℕ) : Label L K := .inr (.inl ())

theorem encoding (m : ℕ) (a : Terms D L) (v : Terms D K) (ω τ : ℝ)
    (hp : 0 < coefficientMass (weight m a v ω τ)) :
    ProjectedUnitaryEncoding
      ((coefficientMass (weight m a v ω τ) : ℂ)⁻¹ • limiting (share m a.op) v.op ω τ)
      (coefficientLCUUnitary (weight m a v ω τ) (branch a v) (start L K))
      (prepareLift (Ket (start L K))) (prepareLift (Ket (start L K))) := by
  rw [← hamiltonian, Finset.smul_sum]
  simp only [smul_smul, mul_comm (coefficientMass _ : ℂ)⁻¹, ← div_eq_mul_inv]
  exact coefficientLCUUnitary_projectedEncoding _ _ _ hp (branch_unitary a v)

theorem zero_hamiltonian (m : ℕ) (a : Terms D L) (v : Terms D K) (ω τ : ℝ)
    (hz : coefficientMass (weight m a v ω τ) = 0) :
    limiting (share m a.op) v.op ω τ = 0 := by
  rw [← hamiltonian]
  simp [(coefficientMass_eq_zero_iff _).mp hz]

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
