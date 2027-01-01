/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Uniform

@[expose] public section

/-!
# Agreement of the Pauli operators with the executed circuit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical

variable {n : ℕ}

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

/-- The bit permutation in the archived Pauli matrix is the X gate of
the circuit, written with its two equality arguments reversed. -/
theorem X_gate (i : Fin n) : Xop i = bitX i := by
  ext x y
  simp [Xop,bitX,toggle,eq_comm]

/-- The operator in (2) generates the same parallel mixer. -/
theorem B_eq (n : ℕ) : Bmat n = mixer (Fin n) := by
  simp only [Bmat,X_gate,mixer]

/-- The triple Pauli sum in (6) is exactly the diagonal centered score. -/
theorem C_eq (A : E3Instance n) : Cmat A = driver A.objectiveValue := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [Cmat,Zop,diagonal_mul_diagonal,Matrix.sum_apply,driver,E3Instance.objectiveValue,
      mul_assoc]
  · simp [Cmat,Zop,diagonal_mul_diagonal,Matrix.sum_apply,driver,h]

/-- Equation (4) with both exponentials evaluated on the paper's actual
Pauli matrices, rather than taking a matrix product as an assumption. -/
theorem equation4 (A : E3Instance n) (β γ : ℝ) :
    (evolve β (Bmat n) * evolve γ (Cmat A)) *ᵥ (fun _ => plusAmp n) =
      qaoaAmp A γ β := by
  rw [B_eq,C_eq,show (fun _ : Basis n => plusAmp n) = plus (Fin n) from
    funext fun x => (plus_eq x).symm]
  funext x
  rw [← centered]
  simp only [state,circuit,Matrix.one_mul,step]

/-- Both exponentials are unitary, without a normalization premise. -/
theorem unitary_factors (A : E3Instance n) (β γ : ℝ) :
    evolve β (Bmat n) ∈ unitaryGroup (Basis n) ℂ ∧
    evolve γ (Cmat A) ∈ unitaryGroup (Basis n) ℂ := by
  rw [B_eq,C_eq]
  exact ⟨evolve_unitary β mixer_hermitian,evolve_unitary γ (driver_hermitian _)⟩

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
