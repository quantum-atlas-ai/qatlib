/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Selector

@[expose] public section

/-!
# A costed record layout for sparse ordered selections

An arbitrary auxiliary code is followed by the actual selection records.
Preparing these bits is a separate charged operation. No coherent memory
lookup is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Addressed

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup Small vacant)

variable {c h k : ℕ} {A : Type}

/-- Remember the original label alongside its ordered record list. -/
def annotate (v : I → Fin h → J) : I ↪ I × (Fin h → J) :=
  ⟨fun x => (x,v x),fun _ _ e => congrArg Prod.fst e⟩

/-- Physical layout, with all redundant readout records counted. -/
def store (f : I ↪ Reg b) (c : J ↪ Reg k) (v : I → Fin h → J) :
    I ↪ Reg (b+space k h) :=
  (annotate v).trans (pair f (many c h))

theorem store_read (f : I ↪ Reg b) (c : J ↪ Reg k) (v : I → Fin h → J)
    (x : I) (i : Fin b) :
    store f c v x (i.castAdd (space k h)) = f x i :=
  prefix_read (f x) (many c h (v x)) i

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {d : Fin D ↪ Reg n} {c : J ↪ Reg k} {U : J → Operator D}

theorem prefixed (f : I ↪ Reg b) (h : ℕ) (hc : Compiles (pair c d) (select U) g) :
    Compiles (pair (pair f (many c h)) d)
      (select (fun x : I × (Fin h → J) => word U x.2)) (h*g) := by
  have hu := hc.series h
  rw [series_selector] at hu
  refine hu.lift (Equiv.prodAssoc I (Fin h → J) (Fin D)).symm
    (fun x => appendData (suffix (space k h) (f x)) n)
    (fun _ => (suffix_place _ _).append _) ?_ ?_
  · rintro i ⟨y,j⟩
    exact (appendData_pair (e:=many c h) (d:=d) (suffix _ (f i)) y j).symm
  · rintro ⟨i,x,u⟩ ⟨j,y,v⟩
    rw [Matrix.kronecker_apply,Matrix.one_apply]
    by_cases hi : i=j <;> by_cases hx : x=y <;> simp [select,hi,hx]

/-- Use a single record selector h times on the same data register at
exactly h times its elementary cost. -/
theorem stored_selection (f : I ↪ Reg b) (v : I → Fin h → J)
    (hc : Compiles (pair c d) (select U) g) :
    Compiles (pair (store f c v) d) (select (fun x => word U (v x))) (h*g) :=
  restrict (prefixed f h hc) (annotate v)

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
