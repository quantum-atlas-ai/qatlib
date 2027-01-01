/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Ledger

@[expose] public section

/-!
# The end-to-end low-weight algorithm with all native gate charges

The two remaining preparation prices refer to checked legal programs
on the same bit code. The schedule and the full diamond bound require
no approximation by a finite gate alphabet.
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

variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : ProductLists d L)
  {t ε : ℝ} {u v : ℕ}

/-- The two preparation obligations with the grid size and cutoff
already determined by time and accuracy. -/
def Ready (t ε : ℝ) (u v : ℕ) :=
  let k := segments L.scale t
  let a := Truncation.allowance k ε
  let r := Truncation.iterations a
  Prepares (L.rows (interval t k r)) (Truncation.bypass m q) r (Truncation.slots a) u v

include hp

set_option synthInstance.maxSize 4096 in
theorem schedule (ht : 0 ≤ t) (hs : Ready L t ε u v) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    let z := Truncation.bypass m q
    Realized d (workspace z r h k)
      (Truncation.simulate L ht ε).map (charge z n r h k u v) := by
  intro k a r h z
  have h₀ := short_interval t L.scale (segments_pos L.scale t)
    (Truncation.iterations_pos a) (segments_le L.scale t)
  have hw := L.short_weight (interval_nonneg ht k r) r h₀
  rw [Truncation.simulate,Truncation.schedule,run_replicate]
  exact channel (L.rows (interval t k r)) z d hp.gate
    (Truncation.identity_branch L _) (by rfl) hw hs k

set_option synthInstance.maxSize 4096 in
/-- The two given elementary preparation prices are the only free
parameters in an ordinary full-accuracy circuit bound. -/
theorem simulate (ht : 0 ≤ t) (he : 0 < ε) (hs : Ready L t ε u v) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    let z := Truncation.bypass m q
    let w := workspace z r h k
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ charge z n r h k u v ∧
      Circuit.discard (Native.output d w gs) = (Truncation.simulate L ht ε).map ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k a r h z w
  obtain ⟨gs,hl,hq,hg,hm⟩ := schedule L d hp ht hs
  refine ⟨gs,hl,hq,hg,hm,?_⟩
  rw [hm]
  exact Truncation.simulate_bound L ht he

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
