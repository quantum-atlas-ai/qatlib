/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Counts

@[expose] public section

/-!
# End-to-end simulation in ordinary gates for arbitrary input parameters

The certified algorithm here is the uncompressed row construction. Its
cost is polynomial in inverse precision. The logarithmic target in Remark 3
requires additional analysis outside the regimes handled separately.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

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


variable (L : Lists D m q) (d : Fin D ≃ Reg n) (h : ProductLists d L)
include h

set_option synthInstance.maxSize 4096 in
theorem run (k r : ℕ) (hk : 0 < k) (hr : 0 < r)
    {t : ℝ} (ht : 0 ≤ t) (hs : t*L.scale ≤ k*Real.log 2) :
    Realized d (workspace (labels m q) k r) (execute L ht hk hr hs).map
      (gates n (labels m q) k r) := by
  rw [execute,run_replicate]
  exact segment_power L d h (interval_nonneg ht k r)
    (L.short_weight (interval_nonneg ht k r) r (short_interval t L.scale hk hr hs)) k

theorem scheduled {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    let k := segments L.scale t
    let r := repetitions k ε
    Realized d (workspace (labels m q) k r) (implementation L ht ε).map
      (gates n (labels m q) k r) :=
  run L d h _ _ (segments_pos _ _) (repetitions_pos _ _) ht (segments_le _ _)

/-- Every counted gate belongs to the actual legal program. The program
has no calls to a data oracle, starts with all work qubits zero and
traces them out at the end. Accuracy is in the full diamond norm. -/
theorem simulate {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    let k := segments L.scale t
    let r := repetitions k ε
    let w := workspace (labels m q) k r
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ gates n (labels m q) k r ∧
      Circuit.discard (output d w gs) = (implementation L ht ε).map ∧
      finiteDiamondNorm (Circuit.discard (output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k r w
  obtain ⟨gs,hl,hq,hg,hm⟩ := scheduled L d h ht ε
  refine ⟨gs,hl,hq,hg,hm,?_⟩
  rw [hm]
  exact implementation_bound L ht he

end Qatlib.Papers.LindbladSim16.MainResults.Native
