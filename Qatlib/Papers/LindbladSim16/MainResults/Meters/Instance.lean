/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Selection

@[expose] public section

/-!
# Record verification as the only remaining Boolean work
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Meters

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Visible Shows Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (flip)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob)

variable {I J A : Type} {D n m q r h b a c k u v g : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Conditional
  (Jump Marked Record Selects purifier good proposal path)
open Qatlib.Papers.LindbladSim16.MainResults.Draw (pass)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection
  (initialJump initialMarked chronological term)
open Qatlib.Papers.LindbladSim16.MainResults.Proposal
  (trialBits recordBits recordCode small innerCost jumpCost)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup)
set_option synthInstance.maxSize 4096

/-- All the tests needed on a dyadic event record. -/
def tests (m q b h : ℕ) :=
  checks (initialJump m b h) (initialMarked m q b h) (pass none)
    (fun p => good (purifier p) (zeroLabel m q))

/-- Computing a live chronological word and five flags costs k
ordinary two-input Boolean operations with shared intermediate bits. -/
def Computes (m q b h k : ℕ) :=
  ∃ y : Outputs m q (2^b) h, Ordered y ∧
    Net (Wires.source (recordCode m q b h)) (tests m q b h ∪ Wires.bits (data y)) k

/-- All input, scratch, and ordered label bits are counted. -/
def bits (m q b h k : ℕ) :=
  2 + recordBits m q b h + k + Native.space (size m q) h

/-- One change between the raw and annotated representations. -/
def changeCost (m q h k : ℕ) :=
  Wires.price k (Native.space (size m q) h)

/-- Price of a controlled proposal or an unconditional proposal with
both tests, two forward calls and one inverse call. -/
def rejectCost (m q h k g : ℕ) :=
  3*(2*changeCost m q h k+g)+2

/-- Price of one full row before the outer amplification. -/
def rowCost (n m q b h k : ℕ) :=
  2*rejectCost m q h k (innerCost m q b h) +
    rejectCost m q h k (jumpCost m b h) + h*oneCost n m q

/-- The ordinary cost includes all workspace initialization. -/
def cost (n m q b h k s : ℕ) :=
  s*(bits m q b h k+1) + s*Native.fullCost (rowCost n m q b h k) 1

theorem layout {y : Outputs m q (2^b) h}
    (hn : Net (Wires.source (recordCode m q b h)) (tests m q b h ∪ Wires.bits (data y)) k) :
    ∃ f : Record m q (2^b) h ↪ Reg (2+recordBits m q b h+k),
      Shows (Wires.record f (data y)) (bits m q b h k) (tests m q b h) ∧
      ∀ U g, Compiles (recordCode m q b h) U g →
        Compiles (Wires.record f (data y)) U (2*changeCost m q h k+g) :=
  hn.bundle

end Qatlib.Papers.LindbladSim16.MainResults.Meters
