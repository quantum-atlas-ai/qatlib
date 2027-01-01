/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Tests

@[expose] public section

/-!
# Chronological record selection and its binary cost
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
open Qatlib.Papers.LindbladSim16.MainResults.Euler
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

/-- One active joint event or the bypass term. -/
abbrev Letter (m q : ℕ) := Option (Fin m) × Label m q

/-- A physical table of the h chronological events. -/
abbrev Outputs (m q r h : ℕ) := Record m q r h → Fin h → Letter m q

/-- A readout table is checked only when both rejection routines pass. -/
def Ordered (y : Outputs m q r h) :=
  ∀ x, pass none x.1 → good (purifier x.1) (zeroLabel m q) x.2 →
    ∀ i, y x i = lookup (path x) i.rev

/-- Number of physical bits per readout letter. -/
def size (m q : ℕ) :=
  Native.width (Fintype.card (Option (Fin m))) + Native.width (Fintype.card (Label m q))

/-- A readout separates the jump label and the coefficient letter. -/
def letter (m q : ℕ) : Letter m q ↪ Reg (size m q) :=
  pair (small _) (small _)

/-- Readout bits to keep beside the candidate event registers. -/
def data (y : Outputs m q r h) (x : Record m q r h) :=
  Native.many (letter m q) h (y x)

/-- A single access includes both coefficient phase and product unitary. -/
def oneCost (n m q : ℕ) := Native.denseCost (size m q) + n*Native.denseCost (size m q+1)

variable (L : Lists D m q) (t : ℝ) (y : Outputs m q r h)

theorem selects (hy : Ordered y) : Selects L t (fun x => word (term L t) (y x)) := by
  intro p x hp hx hm hc
  exact (congrArg (word (term L t)) (funext (hy (p,x) hp hx))).trans
    (Rejection.selects L t p x hp hx hm hc)

private theorem sequence_unitary :
    ∀ z : Fin h → Letter m q, word (term L t) z ∈ Matrix.unitaryGroup _ ℂ := by
  induction h with
  | zero => exact fun _ => one_mem _
  | succ h ih => exact fun z => mul_mem (ih (fun i => z i.succ)) (Rejection.term_unitary _ _ _)

theorem word_unitary (x : Record m q r h) :
    word (term L t) (y x) ∈ Matrix.unitaryGroup _ ℂ := sequence_unitary L t _

theorem selector (f : Record m q r h ↪ Reg a) (d : Fin D ≃ Reg n)
    (hp : Native.ProductLists d L) :
    Compiles (pair (Wires.record f (data y)) d.toEmbedding)
      (select (fun x => word (term L t) (y x))) (h*oneCost n m q) := by
  have hn : 0 < size m q := Nat.add_pos_left (Native.width_pos _) _
  have hs := Native.select_terms d (letter m q) hn (term L t)
    (fun x => (hp.gate x.1 x.2).phase _)
  exact Addressed.stored_selection f y hs

end Qatlib.Papers.LindbladSim16.MainResults.Meters
