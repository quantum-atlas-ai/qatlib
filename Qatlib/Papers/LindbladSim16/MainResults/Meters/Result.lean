/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Power

@[expose] public section

/-!
# A finite ordinary ledger for a compiled chronological readout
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
open Qatlib.Papers.LindbladSim16.MainResults.Euler

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass identity_branch)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection
  (uniform uniform_prob uniform_unitary jumps indicators)
variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : Native.ProductLists d L)
  {t ε : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth grid)

include hp

theorem schedule (ht : 0 ≤ t) (ε : ℝ) (hc :
    let a := allowance (segments L.scale t) ε
    Computes m q (depth a) (Truncation.slots a) k) :
    let s := segments L.scale t
    let a := allowance s ε
    let b := depth a
    let h := Truncation.slots a
    Native.Realized d (s*(bits m q b h k+1)) (Rejection.simulation L t ε)
      (cost n m q b h k s) := by
  intro s a b h
  have hs := short_interval t L.scale (segments_pos _ _) (Refinement.grid_pos a) (segments_le _ _)
  exact power (b:=b) (h:=h) L d hp (interval_nonneg ht s (grid a)) hs hc s

/-- Only the classical readout antecedent remains. In particular no
state preparation, quantum arithmetic, oracle, or free controlled gate
is assumed beyond the given product decomposition. -/
theorem ordinary (ht : 0 ≤ t) (he : 0 < ε) (hc :
    let a := allowance (segments L.scale t) ε
    Computes m q (depth a) (Truncation.slots a) k) :
    let s := segments L.scale t
    let a := allowance s ε
    let b := depth a
    let h := Truncation.slots a
    let w := s*(bits m q b h k+1)
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ cost n m q b h k s ∧
      Circuit.discard (Native.output d w gs) = Rejection.simulation L t ε ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro s a b h w
  obtain ⟨gs,hl,hq,hg,hm⟩ := schedule L d hp ht ε hc
  exact ⟨gs,hl,hq,hg,hm,by rw [hm]; exact Rejection.simulation_bound L ht he⟩

end Qatlib.Papers.LindbladSim16.MainResults.Meters
