/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Single-mark queries with an unrestricted workspace

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ENNReal Topology
open Filter


variable {W : Type}

/-- A Boolean predicate promised to be one at precisely the address x. -/
def singletonInput (x i : Fin n) : Fin 2 := if x=i then 1 else 0

/-- The ordinary reversible binary search oracle in the Fourier basis
of the response register. Workspace and address layout are free. -/
def query (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) :=
  phaseKrausOracle e (singletonInput x)

private theorem binary (a b : Fin 2) :
    phaseFactor a b = if a=1 ∧ b=1 then -1 else 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [phaseFactor]
  convert Complex.exp_pi_mul_I using 1
  congr 1
  ring

/-- At a basis label the sign is negative precisely when the address
is marked and the response is the nontrivial Fourier character. -/
theorem query_eq (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) :
    query e x = Matrix.diagonal (fun i : Fin d =>
      if x=(e i).1.1 ∧ (e i).1.2=1 then (-1:ℂ) else 1) := by
  ext i j
  change phaseOracle (W := W) (singletonInput x) (e i) (e j) = _
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,phaseOracle,Matrix.of_apply,ite_eq_left rfl]
    change phaseFactor (singletonInput x (e i).1.1) (e i).1.2 = _
    rw [binary]
    by_cases hx : x=(e i).1.1 <;> simp [singletonInput,hx]
  · rw [Matrix.diagonal_apply_ne _ h,phaseOracle,Matrix.of_apply,ite_eq_right (e.injective.ne h)]

/-- The sign oracle is a unitary on the complete register. -/
theorem query_unitary (e : Fin d ≃ (Fin n × Fin 2) × W) (x : Fin n) :
    query e x ∈ unitaryGroup (Fin d) ℂ := by
  rw [query_eq,Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    by_cases ha : x=(e i).1.1 ∧ (e i).1.2=1 <;> simp [ha]
  · simp [h]

/-- The scalar sign-change estimate applies to this physical oracle. -/
theorem query_call (e : Fin d ≃ (Fin n × Fin 2) × W) : OneCall (query e) := by
  apply sign_call
  intro i
  by_cases h : (e i).1.2=1
  · right
    refine ⟨(e i).1.1,fun x B j => ?_⟩
    rw [query_eq,Matrix.diagonal_mul]
    by_cases hx : x=(e i).1.1 <;> simp [hx,h]
  · left
    intro x B j
    rw [query_eq,Matrix.diagonal_mul]
    simp [h]

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
