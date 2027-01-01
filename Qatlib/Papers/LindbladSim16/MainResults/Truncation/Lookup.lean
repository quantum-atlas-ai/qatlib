/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Rows

@[expose] public section

/-!
# Removing identity operations from each selected word

The listed labels are in matrix multiplication order. A missing slot
reads the distinguished identity label. The resulting h factors give
exactly the action of the length-n word.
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

variable [DecidableEq A]

/-- A list of the occupied labels in matrix multiplication order. -/
def activeList (z : A) : {n : ℕ} → (Fin n → A) → List A
  | 0, _ => []
  | n+1, a => activeList z (fun i : Fin n => a i.succ) ++
      if a 0 = z then [] else [a 0]

theorem active_length (z : A) (a : Fin n → A) :
    (activeList z a).length = count z a := by
  induction n with
  | zero => simp [activeList,count]
  | succ n ih =>
    rw [activeList,List.length_append,ih,count_succ,add_comm]
    by_cases h : a 0 = z <;> simp [h,bit]

theorem active_action (z : A) (U : A → Operator D) (hz : U z = 1)
    (a : Fin n → A) :
    ((activeList z a).map U).prod = word U a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [activeList,List.map_append,List.prod_append,ih,word]
    by_cases h : a 0 = z <;> simp [h,hz]

omit [DecidableEq A] in
private theorem fill (z : A) (U : A → Operator D) (hz : U z = 1) (l : List A)
    (hl : l.length ≤ h) :
    (List.ofFn fun i : Fin h => U (l.getD i.val z)).prod = (l.map U).prod := by
  induction h generalizing l with
  | zero =>
    have he : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    simp [he]
  | succ h ih =>
    cases l with
    | nil => simp [List.getD,hz]
    | cons x xs =>
      rw [List.ofFn_succ,List.prod_cons,List.map_cons,List.prod_cons]
      simpa only [Fin.val_succ,List.getD_cons_succ,Fin.val_zero,List.getD_cons_zero] using
        congrArg (fun M => U x * M) (ih xs (by simpa using hl))

/-- Control value loaded from the ith occupied position or the blank. -/
def lookup {z : A} (a : Small z n h) (i : Fin h) := (activeList z a.val).getD i.val z

/-- The noncommuting product preserves the original order. -/
theorem lookup_action {z : A} (U : A → Operator D) (hz : U z = 1) (a : Small z n h) :
    (List.ofFn fun i : Fin h => U (lookup a i)).prod = word U a.val :=
  (fill z U hz _ ((active_length _ _).le.trans a.property)).trans
    (active_action z U hz a.val)

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
