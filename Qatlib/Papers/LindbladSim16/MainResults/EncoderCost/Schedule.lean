/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.EncoderCost.Ledger
public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Result

@[expose] public section

/-!
# Full diamond accuracy with the actual cost of the basis changes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.EncoderCost

open Matrix
open scoped Kronecker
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
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

set_option synthInstance.maxSize 4096

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged global_sign)

variable {u : ℕ} (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : ProductLists d L)

variable {ε : ℝ}

/-- Require a program for the encoder at the specific interval
and cutoff dictated by the time and the target precision. -/
def Ready (t ε : ℝ) (u : ℕ) :=
  let k := segments L.scale t
  let a := Truncation.allowance k ε
  let r := Truncation.iterations a
  Fits L (interval t k r) r (Truncation.slots a) u

include hp

theorem schedule (ht : 0 ≤ t) (he : Ready L t ε u) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    Realized d (workspace m q r h k) (Truncation.simulate L ht ε).map
      (charge n m q r h k u) := by
  intro k a r h
  have hs := short_interval t L.scale (segments_pos L.scale t)
    (Truncation.iterations_pos a) (segments_le L.scale t)
  have hw := L.short_weight (interval_nonneg ht k r) r hs
  rw [Truncation.simulate,Truncation.schedule,run_replicate]
  exact channel L d hp he hw k

/-- A single ordinary circuit achieves the full diamond target.
It includes the encoder and its inverse six times per segment
in total, and three sets of h ordered selection layers. -/
theorem simulate (ht : 0 ≤ t) (hε : 0 < ε) (he : Ready L t ε u) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    let w := workspace m q r h k
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ charge n m q r h k u ∧
      Circuit.discard (Native.output d w gs) = (Truncation.simulate L ht ε).map ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k a r h w
  obtain ⟨gs,hl,hq,hg,hm⟩ := schedule L d hp ht he
  refine ⟨gs,hl,hq,hg,hm,?_⟩
  rw [hm]
  exact Truncation.simulate_bound L ht hε

/-- Unconditional finite version with an explicit dense encoder.
Its cost can grow exponentially in the address width. -/
theorem finite (ht : 0 ≤ t) (hε : 0 < ε) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    let w := workspace m q r h k
    let u := denseCost (TwoWord.bits m q r h)
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ charge n m q r h k u ∧
      Circuit.discard (Native.output d w gs) = (Truncation.simulate L ht ε).map ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k a r h w u
  exact simulate L d hp ht hε (fallback L (interval t k r) r h)

end Qatlib.Papers.LindbladSim16.MainResults.EncoderCost
