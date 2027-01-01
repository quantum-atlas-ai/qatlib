/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Moderate
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Network

@[expose] public section

/-!
# Repeated native controlled operations on explicitly stored records

A read-only selector preserves every address. Repeated independent
address registers therefore select a complete noncommuting product in
chronological order, including inactive slots.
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

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem controlled_entry (U : I → Operator D) (x y : I) :
    entry (select U) x y = if x=y then U x else 0 := by
  ext i j
  by_cases h : x=y <;> simp [entry,select,h]

/-- Independent controls on a single system concatenate to the exact
selection of a Kraus word. -/
theorem series_selector (U : I → Operator D) (h : ℕ) :
    series (select U) h = select (word (n:=h) U) := by
  induction h with
  | zero =>
    rw [series]
    ext ⟨x,i⟩ ⟨y,j⟩
    rw [Subsingleton.elim x y]
    simp [select,word,Matrix.one_apply]
  | succ h ih =>
    ext ⟨x,i⟩ ⟨y,j⟩
    let a := fun k : Fin h => x k.succ
    let c := fun k : Fin h => y k.succ
    change entry (fresh (select U) (series (select U) h)) (x 0,a) (y 0,c) i j =
      entry (select (word (n:=h+1) U)) x y i j
    rw [fresh_entry,ih,controlled_entry,controlled_entry,controlled_entry]
    by_cases he : x=y
    · subst y
      simp only [a,c,ite_true,word]
    · rw [ite_eq_right he]
      by_cases h0 : x 0 = y 0
      · have hc : a ≠ c := by
          intro e
          exact he (funext fun k => Fin.cases h0 (congrFun e) k)
        rw [ite_eq_right hc,Matrix.zero_mul]
      · rw [ite_eq_right h0,Matrix.mul_zero]

variable [Fintype J] [DecidableEq J]

/-- Restrict a selection table to an injected subset of control labels.
The same gate list acts on that subcode without adding a routing oracle. -/
theorem restrict {f : I ↪ Reg b} {d : Fin D ↪ Reg n} {U : I → Operator D}
    (hc : Compiles (pair f d) (select U) g) (v : J ↪ I) :
    Compiles (pair (v.trans f) d) (select (fun j => U (v j))) g := by
  obtain ⟨gs,hl,hg,he⟩ := hc
  refine ⟨gs,hl,hg,?_⟩
  ext x ⟨j,i⟩
  have h := congrArg (fun M : Matrix (Reg (b+n)) (I × Fin D) ℂ => M x (v j,i)) he
  rw [packed_column,Matrix.mul_apply] at h
  rw [packed_column,Matrix.mul_apply]
  refine h.trans ?_
  simp only [Fintype.sum_prod_type,select,Matrix.of_apply,mul_ite,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
