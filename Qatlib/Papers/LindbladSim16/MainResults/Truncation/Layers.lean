/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Multiplex

@[expose] public section

/-!
# At most h controlled lookups per compressed row circuit

Each slot addresses one original joint label and its system gate. The
conditional preparations, coefficient phases and selection controls are
retained as explicit matrices.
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

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- Preparation of the compressed list for one purifier address. -/
def loadRow (j : Small z.1 n h) : Gate (Small z n h) D :=
  let C := compressed R z n h
  if 0 < C.mass j then prepareRegister (coefficientPrepare (C.coeff j) (vacant z n h))
    else 1

/-- Phase of a compressed coefficient, with the zero row bypassed. -/
def phaseRow (j : Small z.1 n h) : Gate (Small z n h) D :=
  let C := compressed R z n h
  if 0 < C.mass j then select (fun a => coefficientPhase (C.coeff j a) • (1 : Operator D))
    else 1

/-- An original unphased system operator, controlled by slot number
and the retained word. -/
def slot (j : Small z.1 n h) (i : Fin h) : Gate (Small z n h) D :=
  if 0 < (compressed R z n h).mass j then
    select (fun a : Small z n h => R.gate (lookup a i).1 (lookup a i).2)
  else 1

theorem slot_unitary (j : Small z.1 n h) (i : Fin h) :
    slot R z j i ∈ Matrix.unitaryGroup _ ℂ := by
  rw [slot]
  split
  · exact select_unitary _ (fun _ => R.unitary _ _)
  · exact one_mem _

theorem row_slots (hz : R.gate z.1 z.2 = 1) (j : Small z.1 n h) :
    (compressed R z n h).row (vacant z n h) j = (loadRow R z j)ᴴ *
      (phaseRow R z j * (List.ofFn (slot R z j)).prod) * loadRow R z j := by
  by_cases hp : 0 < (compressed R z n h).mass j
  · let U := fun i : Fin h => fun a : Small z n h => R.gate (lookup a i).1 (lookup a i).2
    have he : (compressed R z n h).gate j = fun a => (List.ofFn fun i => U i a).prod := by
      funext a
      exact (lookup_action (fun p : J × A => R.gate p.1 p.2) hz a).symm
    have hs : slot R z j = fun i => select (U i) := by
      funext i
      rw [slot,ite_eq_left hp]
    rw [Rows.row,ite_eq_left hp,coefficientLCUUnitary,he,select_controlled,hs]
    simp only [loadRow,phaseRow,ite_eq_left hp]
  · have hs : slot R z j = fun _ => 1 := by
      funext i
      rw [slot,ite_eq_right hp]
    rw [Rows.row,ite_eq_right hp,hs]
    simp [loadRow,phaseRow,hp]

/-- The same h layers serve all purifier labels coherently. -/
theorem controlled_slots (hz : R.gate z.1 z.2 = 1) (n h : ℕ) :
    select ((compressed R z n h).row (vacant z n h)) =
      select (fun j : Small z.1 n h => (loadRow R z j)ᴴ) *
        (select (phaseRow R z (n := n) (h := h)) *
        (List.ofFn fun i => select (fun j : Small z.1 n h => slot R z j i)).prod) *
          select (loadRow R z (n := n) (h := h)) := by
  rw [select_prod (fun i j => slot R z j i),select_mul,select_mul,select_mul]
  exact congrArg select (funext (row_slots R z hz))

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
