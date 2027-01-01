/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ShortControl.Visible

@[expose] public section

/-!
# A direct scan of a product table and its ordered repetitions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ShortControl

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Wires
  (Moves source cellPrice Visible pad)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean
  (Has constants equals)

variable {I J : Type} {b c n k g D m q r h : ℕ}


/-- Test one table entry and apply its product operator to n data
bits. Both halves of the equality computation are charged. -/
def cost (n b : ℕ) := 2*(2+cellPrice*(b*2))+(denseCost 1+n*denseCost 2)

variable [Fintype I] [DecidableEq I]
    (e : I ↪ Reg b) (d : Fin D ≃ Reg n)

theorem single (a : I) (U : Operator D) (hu : IsString d U) :
    Compiles (pair (clean e (b*2)) d.toEmbedding)
      (select (fun x => if x=a then U else 1)) (cost n b) := by
  have hp := equals (e:=e) (x:=id) (constants e) Set.subset_union_left a
  have hh := controlled hp d U hu
  simpa only [id_eq,decide_eq_true_eq,cost] using hh

private theorem subset (U : I → Operator D) (hu : ∀ i, IsString d (U i)) (s : Finset I) :
    Compiles (pair (clean e (b*2)) d.toEmbedding)
      (select (fun x => if x ∈ s then U x else 1)) (s.card*cost n b) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,ite_false,select_one,Finset.card_empty,zero_mul]
    exact Compiles.identity _
  | @insert a s ha ih =>
    have h := (single e d a (U a) (hu a)).mul ih
    rw [select_mul] at h
    rw [Finset.card_insert_of_notMem ha,Nat.add_mul,one_mul,add_comm (s.card*_)]
    convert! h using 1
    refine congrArg select (funext fun i => ?_)
    by_cases hi : i=a
    · subst i
      simp [ha]
    · simp [hi]

/-- A physical implementation of the multiplexed unitary on an
arbitrary address code. It preserves the controls and the clean scratch
bits, including at inactive table entries. -/
theorem table (U : I → Operator D) (hu : ∀ i, IsString d (U i)) :
    Compiles (pair (clean e (b*2)) d.toEmbedding)
      (select U) (Fintype.card I * cost n b) := by
  simpa using subset e d U hu Finset.univ

/-- The table of Eq. (19) with two explicitly counted binary fields.
The displayed bound does not assume a free multiplexor. -/
theorem equation19 (U : Fin m × Fin q → Operator D) (hu : ∀ a, IsString d (U a))
    (x : Fin m ↪ Reg b) (y : Fin q ↪ Reg c) :
    Compiles (pair (clean (pair x y) ((b+c)*2)) d.toEmbedding)
      (select U) (m*q*cost n (b+c)) := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using table (pair x y) d U hu

/-- For the h ordered selections the physical program and the cost
refer to the same control-preserving product. -/
theorem repeated (U : I → Operator D) (hu : ∀ i, IsString d (U i)) (h : ℕ) :
    Compiles (pair (many (clean e (b*2)) h) d.toEmbedding)
      (select (Euler.word (n:=h) U)) (h*(Fintype.card I * cost n b)) := by
  have hh := (table e d U hu).series h
  rw [Addressed.series_selector] at hh
  exact hh

end Qatlib.Papers.LindbladSim16.MainResults.ShortControl
