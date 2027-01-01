/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# One call in either response basis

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

variable [DecidableEq W]

/-- Apply the one-qubit Fourier transform on the wire carrying the answer. -/
def turn (e : Fin d ≃ (Fin n × Fin 2) × W) := bank e (fun _ => hadamard)

/-- Marked addresses apply X to the answer, leaving any workspace intact. -/
def bitQuery (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) :=
  bank e (fun i => if x=i then pauliX else 1)

private theorem two_entries (i j : Fin 2) :
    pauliZ i j = if i=j then if i=1 then (-1:ℂ) else 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-- In the Fourier basis a marked address applies Z. -/
theorem phase_bank (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) :
    query e x = bank e (fun i => if x=i then pauliZ else 1) := by
  rw [query_eq]
  ext i j
  rw [bank_eq]
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,ite_eq_left rfl]
    by_cases hx : x=(e i).1.1 <;> simp [hx,two_entries]
  · rw [Matrix.diagonal_apply_ne _ h]
    split
    · next ha =>
        have hh : (e i).1.2 ≠ (e j).1.2 := by
          intro he
          exact h (e.injective (Prod.ext (Prod.ext (Prod.mk.inj ha).1 he) (Prod.mk.inj ha).2))
        by_cases hx : x=(e i).1.1 <;> simp [hx,two_entries,hh]
    · rfl

variable [Fintype W]

/-- The basis change is unitary on every legal register layout. -/
theorem turn_unitary (e : Fin d ≃ (Fin n × Fin 2) × W) :
    turn e ∈ unitaryGroup (Fin d) ℂ :=
  bank_unitary e (fun _ => hadamard_unitary)

/-- Applying the basis change twice restores the register. -/
theorem turn_twice (e : Fin d ≃ (Fin n × Fin 2) × W) :
    turn e * turn e = 1 := by
  rw [turn,bank_mul]
  simp only [hadamard_sq,bank_one]

/-- One sign query implements the ordinary reversible Boolean query. -/
theorem change_basis (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) :
    turn e * query e x * turn e = bitQuery e x := by
  rw [turn,phase_bank,bank_mul,bank_mul,bitQuery]
  congr 1
  funext i
  by_cases h : x=i <;> simp [h]

/-- The inverse conversion also uses a single query. -/
theorem unchange (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) :
    turn e * bitQuery e x * turn e = query e x := by
  rw [← change_basis,← Matrix.mul_assoc,← Matrix.mul_assoc,
    turn_twice,Matrix.one_mul,Matrix.mul_assoc,turn_twice,Matrix.mul_one]

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
