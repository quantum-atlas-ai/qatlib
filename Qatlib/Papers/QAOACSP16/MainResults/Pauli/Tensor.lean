/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Pauli.Tetrahedron
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Tensor products of explicit kets and Pauli matrices

The register is indexed by assignments of computational basis
labels to the qubits. Matrix multiplication and all expectations
factor over the sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Pauli

open Matrix Qatlib.Foundations.PureStateMath.QubitPauli
open scoped Matrix

variable {V : Type} [Fintype V]

/-- Product vector in the standard basis. -/
def tensor (u : V → Fin 2 → ℂ) (z : V → Fin 2) := ∏ v, u v (z v)

/-- Tensor product of one matrix per qubit. -/
def matrix (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ := Matrix.of fun z w => ∏ v, A v (z v) (w v)

/-- The physical state described by the two bits at each site. -/
def state (x : V × Bool → Bool) := tensor fun v => ket (x (v,false)) (x (v,true))

/-- A complete Pauli word, including all identity factors. -/
def word (σ : V → Fin 4) := matrix fun v => pauliMatrix (σ v)

/-- Each word is Hermitian. -/
theorem word_hermitian (σ : V → Fin 4) : (word σ).IsHermitian := by
  have h (a : Fin 4) : (pauliMatrix a)ᴴ = pauliMatrix a := by
    fin_cases a <;> simp [pauliMatrix]
  ext z w
  simp only [word,matrix,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A (z v) (w v)) (h (σ v))

variable [DecidableEq V]

/-- A matrix tensor acts on each factor independently. -/
theorem apply_tensor (A : V → Matrix (Fin 2) (Fin 2) ℂ) (u : V → Fin 2 → ℂ) :
    matrix A *ᵥ tensor u = tensor fun v => A v *ᵥ u v := by
  funext z
  simp only [mulVec,dotProduct,matrix,tensor,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun v j => A v (z v) j * u v j)).symm

/-- Multiplicativity of the complex inner product. -/
theorem inner_tensor (u v : V → Fin 2 → ℂ) :
    star (tensor u) ⬝ᵥ tensor v = ∏ i, star (u i) ⬝ᵥ v i := by
  simp only [dotProduct,tensor,Pi.star_apply,star_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => star (u i j) * v i j)).symm

/-- The output of the classical encoding is a normalized product state. -/
theorem state_unit (x : V × Bool → Bool) : star (state x) ⬝ᵥ state x = 1 := by
  simp only [state,inner_tensor,ket_unit,Finset.prod_const_one]

/-- Trace of the tensor product word. -/
theorem word_trace (σ : V → Fin 4) :
    (word σ).trace = ∏ v, (pauliMatrix (σ v)).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,word,matrix,Matrix.of_apply]
  exact (Fintype.prod_sum (fun v j => pauliMatrix (σ v) j j)).symm

end Qatlib.Papers.QAOACSP16.MainResults.Pauli
