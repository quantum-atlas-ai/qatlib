/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Power
public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Program

@[expose] public section

/-!
# Per-segment register and gate budgets for finite sparse replies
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

open Qatlib.Papers.LindbladSim16.MainResults.Meters (bits size changeCost rejectCost)
open Qatlib.Papers.LindbladSim16.MainResults.Proposal (innerCost jumpCost)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged)

/-- Additional clean work bits used by the conditional signed words.
These bits can be reused across the entire chronological selector. -/
def scratch (Q : Relative.Device Ω) (n m q b h k : ℕ) :=
  QueryPermutation.workspace (bits m q b h k+n)
    (SlotLogic.budget Q n (size m q*2))

/-- Original record, classical test outputs, selected addresses,
the two constant bits and the full selector workspace. -/
def registers (Q : Relative.Device Ω) (n m q b h k : ℕ) :=
  2+bits m q b h k+scratch Q n m q b h k

/-- Cost of both rejection routines, indicator unpreparation
and every retained chronological slot. -/
def rowCost (Q : Relative.Device Ω) (n m q b h k : ℕ) :=
  2*rejectCost m q h k (innerCost m q b h) +
    rejectCost m q h k (jumpCost m b h) +
    h*QuerySelector.one Q (bits m q b h k) n m q

/-- The extra one-bit work register is the dilution coin. -/
def workspace (Q : Relative.Device Ω) (n m q b h k s : ℕ) :=
  s*(registers Q n m q b h k+1)

def cost (Q : Relative.Device Ω) (n m q b h k s : ℕ) :=
  workspace Q n m q b h k s + s*Native.fullCost (rowCost Q n m q b h k) 1

/-- Tagged bits stay at fixed addresses after adding the selector
workspace, so the two controlled tests still use their old gates. -/
theorem retain {J A : Type} [DecidableEq J] [DecidableEq A] {j : J} {z : A}
    {e : J × A ↪ Reg b} (he : Tagged e j z) (k : ℕ) :
    Tagged (Wires.pad e k) j z := by
  obtain ⟨i,l,hi,hl⟩ := he
  have hr (x : J × A) (p : Fin b) :
      Wires.pad e k x ((Fin.natAdd 2 p).castAdd k) = e x p :=
    (Native.prefix_read _ (fun _ : Fin k => false) (Fin.natAdd 2 p)).trans
      (Native.suffix_read ![false,true] (e x) p)
  exact ⟨_,_,fun x => (hr x i).trans (hi x),fun x => (hr x l).trans (hl x)⟩

end Qatlib.Papers.LindbladSim16.MainResults.SparseProgram
