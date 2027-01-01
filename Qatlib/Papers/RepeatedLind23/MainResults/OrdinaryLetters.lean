/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryBlock

@[expose] public section

/-!
# A two-oracle instruction list for ordinary block calls

The instruction tags distinguish preparation, selection and fixed gates.
The Boolean on a query chooses its direction. It is a compile-time flag,
not an extra quantum control.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-- The primitive queries have no quantum control. A true flag takes the adjoint. -/
inductive Letter (J I : Type)
  | prep (inverse : Bool)
  | pick (inverse : Bool)
  | gate (V : Matrix (Space J I) (Space J I) ℂ)

/-- Substitute the two supplied oracle matrices in an instruction. -/
def value (P S : Matrix (J × I) (J × I) ℂ) : Letter J I → Matrix (Space J I) (Space J I) ℂ
  | .prep b => bare J (if b then Pᴴ else P)
  | .pick b => bare J (if b then Sᴴ else S)
  | .gate V => V

/-- Evaluate a word in matrix-product order. -/
def execute (P S : Matrix (J × I) (J × I) ℂ) :
    List (Letter J I) → Matrix (Space J I) (Space J I) ℂ
  | [] => 1
  | l :: w => value P S l * execute P S w

/-- Count ordinary preparations, ordinary selections and all remaining matrix gates. -/
def costs : List (Letter J I) → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | .prep _ :: w => let (p,s,g) := costs w; (p+1,s,g)
  | .pick _ :: w => let (p,s,g) := costs w; (p,s+1,g)
  | .gate _ :: w => let (p,s,g) := costs w; (p,s,g+1)

/-- Emit a block or adjoint block followed in the list by the given suffix. -/
def segment (K : Matrix I I ℂ) (b : Bool) (w : List (Letter J I)) : List (Letter J I) :=
  .prep true :: .gate (undo J (if b then Kᴴ else K)) :: .gate (exchange J I) ::
    .pick b :: .gate (exchange J I) :: .prep false :: w

/-- Replace each logical call with its ordinary two-oracle implementation. -/
def emit (K : Matrix I I ℂ) : List (AdjointStep (Host (J × I))) → List (Letter J I)
  | [] => []
  | .gate V :: w => .gate (parallelOracle (J := J) V) :: emit K w
  | .forward :: w => segment K false (emit K w)
  | .backward :: w => segment K true (emit K w)

omit [Fintype J] [Fintype I] in
/-- Per logical query the compiler emits two preparations, one selection and
three fixed gates. Original logical gates each contribute one matrix gate. -/
theorem emit_costs (K : Matrix I I ℂ) (w : List (AdjointStep (Host (J × I)))) :
    costs (emit K w) =
      (2 * adjointQueryCount w,adjointQueryCount w,adjointGateCount w + 3 * adjointQueryCount w) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l <;> simp only [emit,segment,costs,adjointQueryCount,adjointGateCount,ih,Prod.mk.injEq]
    all_goals simp only [true_and]; omega

/-- One syntactic segment evaluates to the prescribed block in the indicated direction. -/
theorem execute_segment (P S : Matrix (J × I) (J × I) ℂ) (K : Matrix I I ℂ)
    (b : Bool) (w : List (Letter J I)) :
    execute P S (segment K b w) = block P (if b then Sᴴ else S) (if b then Kᴴ else K)
      * execute P S w := by
  simp only [execute,segment,value,block,Matrix.mul_assoc,ite_true,Bool.false_eq_true,ite_false]

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
