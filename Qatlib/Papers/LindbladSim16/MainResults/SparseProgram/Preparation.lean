/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Family

@[expose] public section

/-!
# Both ordinary rejection routines in the annotated sample code
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseProgram

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m b a l : ℕ} {S t ε τ : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (jumps indicators uniform)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Compiled Realized)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair Compiles)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (zeroLabel)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {h k r q u g : ℕ} {v : Fin D ≃ Reg n}
set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (compressed bypass identity_branch vacant)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (initialJump initialMarked term)
open Qatlib.Papers.LindbladSim16.MainResults.Meters (Outputs Ordered)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional (Record Jump Marked)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Rows)

variable {Ω : Type} {Q : Relative.Device Ω}

open Qatlib.Papers.LindbladSim16.MainResults.Meters (rejectCost tests data)
open Qatlib.Papers.LindbladSim16.MainResults.Proposal (innerCost jumpCost recordBits recordCode)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged)

/-- A shared physical record carries the ordered letters and the
flags for both rejection routines. The input list here is fixed. -/
theorem preparation (L : Lists D m q) (ht : 0 ≤ t)
    (hs : ((2^b:ℕ):ℝ)*(t*L.scale) ≤ Real.log 2)
    {y : Outputs m q (2^b) h}
    (hn : Wires.Net (Wires.source (recordCode m q b h))
      (tests m q b h ∪ Wires.bits (data y)) k) :
    ∃ f : Record m q (2^b) h ↪ Reg (2+recordBits m q b h+k),
      let e := Wires.record f (data y)
      Tagged e (initialJump m b h) (initialMarked m q b h) ∧
      Compiles e (select (indicators L t (uniform b) (start b)))
        (rejectCost m q h k (innerCost m q b h)) ∧
      Compiles e (jumps L t (uniform b) (start b) h ⊗ₖ
        (1 : Matrix (Marked m q (2^b) h) _ ℂ)) (rejectCost m q h k (jumpCost m b h)) := by
  obtain ⟨f,hf,hr⟩ := Meters.layout hn
  unfold tests at hf
  have hi := Meters.inner hf (hr _ _ (Proposal.both L ht hs h).2)
  have ho := Meters.outer hf (hr _ _ (Proposal.both L ht hs h).1)
  exact ⟨f,Meters.tagged hf,hi,ho⟩

end Qatlib.Papers.LindbladSim16.MainResults.SparseProgram
