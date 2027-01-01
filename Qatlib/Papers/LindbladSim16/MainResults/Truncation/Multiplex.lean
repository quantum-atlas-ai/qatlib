/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Lookup

@[expose] public section

/-!
# Products of controlled matrices on a common label register

These identities rearrange the same operators without measuring their
control registers. The order of the system products is preserved.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [DecidableEq I] in
theorem select_mul (U V : A → Matrix I I ℂ) :
    select U * select V = select (fun a => U a * V a) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single a]
  · by_cases ha : a = b <;> simp [select,ha,Matrix.mul_apply]
  · intro c _ hc
    simp [select,Ne.symm hc]
  · simp

omit [Fintype I] [Fintype A] in
theorem select_one : select (fun _ : A => (1 : Matrix I I ℂ)) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases ha : a = b <;> simp [select,Matrix.one_apply,ha]

theorem select_prod (U : Fin h → A → Matrix I I ℂ) :
    (List.ofFn fun i => select (U i)).prod =
      select (fun a => (List.ofFn fun i => U i a).prod) := by
  induction h with
  | zero => simp [select_one]
  | succ h ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => U i.succ),select_mul]
    congr 1
    funext a
    rw [List.ofFn_succ,List.prod_cons]

theorem select_controlled (c : A → ℂ) (U : Fin h → A → Matrix I I ℂ) :
    select (phaseAbsorbed c (fun a => (List.ofFn fun i => U i a).prod)) =
      select (fun a => coefficientPhase (c a) • (1 : Matrix I I ℂ)) *
        (List.ofFn fun i => select (U i)).prod := by
  rw [select_prod,select_mul]
  simp only [Matrix.smul_mul,Matrix.one_mul]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
