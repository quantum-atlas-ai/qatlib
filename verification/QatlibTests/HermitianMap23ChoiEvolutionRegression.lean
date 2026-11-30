/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HermitianMap23.MainResults.ChoiEvolution
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Qubit witnesses for Hermitian-preserving map exponentiation

A computational-basis projector and a coherent qubit state have a nonzero commutator.
The identity map's Choi Hamiltonian therefore induces nontrivial first-order evolution.
An input-only projector gives a non-scalar example for the partial-trace kernel.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HermitianMap23.MainResults
open scoped Kronecker Matrix

namespace QatlibTests.HermitianMap23ChoiEvolution

/-- The qubit projector onto the first computational basis state. -/
private noncomputable def ρ : Operator 2 := !![1, 0; 0, 0]

/-- The coherent qubit projector onto the equal superposition of both basis states. -/
private noncomputable def σ : Operator 2 := !![1/2, 1/2; 1/2, 1/2]

/-- The input projector has trace one, so discarding a fresh copy preserves normalization. -/
private theorem input_trace : ρ.trace = 1 := by
  norm_num [Matrix.trace, Fin.sum_univ_two, ρ]

/-- The identity map yields a Hermitian joint Hamiltonian on two qubits. -/
example : (choiHamiltonian (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)).IsHermitian :=
  choiHamiltonian_isHermitian _ fun _ h => h

/-- The reduced commutator has a nonzero off-diagonal entry for the two qubit projectors. -/
example :
    let H := choiHamiltonian (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2)
    (H * (ρ ⊗ₖ σ) - (ρ ⊗ₖ σ) * H).traceLeft 0 1 = 1/2 := by
  dsimp only
  rw [traceLeft_choi_commutator]
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, ρ, σ]

/-- The same noncommuting inputs satisfy the trace-norm quadratic remainder bound. -/
example :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ →
      traceNorm (hmeOutput LinearMap.id ρ σ t - evolve ρ σ t) ≤ C * t ^ 2 :=
  hme_traceNorm_quadratic LinearMap.id ρ σ input_trace

/-- The kernel theorem accepts a non-scalar operator supported on the discarded qubit. -/
example : ∃ M : Operator 2,
    ρ ⊗ₖ (1 : Operator 2) = M ⊗ₖ (1 : Operator 2) ∧ M 0 0 ≠ M 1 1 := by
  let B := ρ ⊗ₖ (1 : Operator 2)
  have hB (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      (B * A - A * B).traceLeft = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [B, ρ, traceLeft, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kronecker_apply, Matrix.one_apply]
  obtain ⟨M, hM⟩ := exists_kronecker_one_of_traceLeft_commutator_eq_zero B hB
  refine ⟨M, hM, ?_⟩
  have h₀ := congrArg (fun X => X (0, 0) (0, 0)) hM
  have h₁ := congrArg (fun X => X (1, 0) (1, 0)) hM
  norm_num [B, ρ, Matrix.kronecker_apply, Matrix.one_apply] at h₀ h₁
  rw [← h₀, ← h₁]
  norm_num

#print axioms choiHamiltonian_isHermitian
#print axioms traceLeft_choi_commutator
#print axioms hme_traceNorm_quadratic
#print axioms exists_kronecker_one_of_traceLeft_commutator_eq_zero

end QatlibTests.HermitianMap23ChoiEvolution
