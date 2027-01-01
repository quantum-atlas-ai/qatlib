/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Labels
public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Assemble

@[expose] public section

/-!
# Complete chronological sparse selector from the retained sample
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QuerySelector

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic (Seen)
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Test layout budget cost)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {D m l d : ℕ} {v : Fin D ≃ Reg n} {d₀ : I ↪ Reg b} {ctrl : I → Bool}
  {U V : Ω → Operator D}

open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank scale lists device input)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label)
open Qatlib.Papers.LindbladSim16.MainResults.Meters (Letter)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (term)

variable {S : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A fixed-width letter test suffices for each controlled term.
The bound includes the scalar phase and the two-word Gram terms. -/
def one (Q : Device Ω) (b n m q : ℕ) :=
  Fintype.card (Letter m q) * (3*cost Q b n (Meters.size m q*2))

set_option synthInstance.maxSize 4096

variable (hS : 0 < S) (v : Fin D ≃ Reg n) (m d l : ℕ)

theorem apply_letter (t : ℝ) {y : I → Letter m (count d n l)}
    (hr : Proposal.Reads d₀ (Meters.letter _ _) y) :
    let Q := device v m d S l
    let q := count d n l
    Compiled Q (fun _ => pair (layout Q d₀ n (Meters.size m q*2)) v.toEmbedding)
      (fun ω => select (fun i => term (lists v l hS ω) t (y i))) (one Q b n m q) := by
  intro Q q
  refine collect y (fun ω => term (lists v l hS ω) t) ?_
  exact fun j => letter hS (Test.equals _ v hr j) l t j

/-- Every recorded slot is processed, including padding. Blank
events need no special assumed device operation. -/
theorem program (t : ℝ) (e : I ↪ Reg b)
    (y : I → Fin h → Letter m (count d n l)) :
    let Q := device v m d S l
    let q := count d n l
    let w := Native.space (Meters.size m q) h
    let f := Wires.record e (fun x => Native.many (Meters.letter m q) h (y x))
    Compiled Q (fun _ => pair (layout Q f n (Meters.size m q*2)) v.toEmbedding)
      (fun ω => select (fun i => word (term (lists v l hS ω) t) (y i)))
      (h*one Q (b+w) n m q) := by
  intro Q q w f
  refine word_program (layout Q f n (Meters.size m q*2)) v y
    (fun ω => term (lists v l hS ω) t) ?_
  exact fun i => apply_letter hS v m d l t (record_read e (Meters.letter m q) y i)

end Qatlib.Papers.LindbladSim16.MainResults.QuerySelector
