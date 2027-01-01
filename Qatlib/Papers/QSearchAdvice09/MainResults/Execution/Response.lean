/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Expectation
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Changing the basis of the response register

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ} {W : Type}

/-- Put the binary response register first to expose two-by-two blocks. -/
def ports (e : Fin d ≃ (Fin n × Fin 2) × W) : Fin d ≃ Fin 2 × (Fin n × W) :=
  e.trans {
    toFun := fun q => (q.1.2,q.1.1,q.2)
    invFun := fun q => ((q.2.1,q.1),q.2.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable [DecidableEq W]

/-- An address-dependent gate on the response bit. -/
def bank (e : Fin d ≃ (Fin n × Fin 2) × W) (g : Fin n → Operator 2) : Operator d :=
  (Matrix.blockDiagonal fun l : Fin n × W => g l.1).submatrix (ports e) (ports e)

/-- The bank leaves the address and workspace labels untouched. -/
theorem bank_eq (e : Fin d ≃ (Fin n × Fin 2) × W) (g : Fin n → Operator 2)
    (i j : Fin d) :
    bank e g i j = if ((e i).1.1,(e i).2) = ((e j).1.1,(e j).2) then
      g (e i).1.1 (e i).1.2 (e j).1.2 else 0 := rfl

/-- Taking the adjoint acts separately on each response block. -/
theorem bank_star (e : Fin d ≃ (Fin n × Fin 2) × W) (g : Fin n → Operator 2) :
    (bank e g)ᴴ = bank e (fun i => (g i)ᴴ) := by
  rw [bank,Matrix.conjTranspose_submatrix,Matrix.blockDiagonal_conjTranspose]
  rfl

/-- A bank of identities is the identity on the given register. -/
theorem bank_one (e : Fin d ≃ (Fin n × Fin 2) × W) :
    bank e (fun _ => 1) = 1 := by
  change (Matrix.blockDiagonal (1 : Fin n × W → Operator 2)).submatrix (ports e) (ports e) = _
  rw [Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]

variable [Fintype W]

/-- Composition on the full register is pointwise composition on the blocks. -/
theorem bank_mul (e : Fin d ≃ (Fin n × Fin 2) × W) (g h : Fin n → Operator 2) :
    bank e g * bank e h = bank e (fun i => g i * h i) := by
  rw [bank,bank,Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal_mul]
  rfl

/-- A unitary block at every address suffices for a unitary bank. -/
theorem bank_unitary (e : Fin d ≃ (Fin n × Fin 2) × W) {g : Fin n → Operator 2}
    (hg : ∀ i, g i ∈ unitaryGroup (Fin 2) ℂ) :
    bank e g ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,bank_star,bank_mul]
  have h (i) : (g i)ᴴ * g i = 1 := (hg i).1
  simp only [h,bank_one]

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
