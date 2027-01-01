/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Charging an ordinary reversible membership query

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

/-- Flip the answer coordinate if and only if the queried address is the mark. -/
def toggle (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) (i : Fin d) :=
  e.symm (((e i).1.1,if x=(e i).1.1 then (e i).1.2+1 else (e i).1.2),(e i).2)

private theorem x_law (i j : Fin 2) :
    pauliX i j = if i=j+1 then (1:ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [pauliX]

/-- The matrix action is the reversible membership bit flip on each ket. -/
theorem bit_ket (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) (j : Fin d) :
    bitQuery e x *ᵥ Ket j = Ket (toggle e x j) := by
  funext i
  change ApplyGate (bitQuery e x) (Ket j) i = _
  rw [applyGate_eq_mulVec_ket,bitQuery,bank_eq]
  change _ = if i=toggle e x j then (1:ℂ) else 0
  have hi : i=toggle e x j ↔ ((e i).1.1=(e j).1.1 ∧
      (e i).1.2=(if x=(e j).1.1 then (e j).1.2+1 else (e j).1.2)) ∧ (e i).2=(e j).2 := by
    rw [← e.apply_eq_iff_eq,toggle,e.apply_symm_apply]
    simp only [Prod.ext_iff]
  simp only [hi]
  by_cases h : x=(e j).1.1 <;> by_cases g : (e i).1.1=(e j).1.1 <;>
    by_cases v : (e i).2=(e j).2 <;>
    simp [h,g,v,x_law,Matrix.one_apply,Prod.mk.injEq]

variable [Fintype W]

/-- Unitarity of the bit query on the whole register. -/
theorem bit_unitary (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) :
    bitQuery e x ∈ unitaryGroup (Fin d) ℂ := by
  apply bank_unitary
  intro i
  split
  · exact QubitPauli.pauliX_unitary
  · exact one_mem _

/-- The same progress bound holds for ordinary binary XOR access.
The two fixed basis changes do not consume queries. -/
theorem bit_call (e : Fin d ≃ (Fin n × Fin 2) × W) : OneCall (bitQuery e) := by
  intro S A
  have h := query_call e S (fun x => turn e * A x)
  simp only [coherent_gate (turn_unitary e),total,gate (turn_unitary e)] at h
  simp only [← change_basis,Matrix.mul_assoc,coherent_gate (turn_unitary e),total]
  exact h

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
