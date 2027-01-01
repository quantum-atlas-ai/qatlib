/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Loads

@[expose] public section

/-!
# Low-weight channels from coherent preparation probabilities
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Completion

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

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : Native.ProductLists d L)
  {t ε : ℝ}

set_option synthInstance.maxSize 4096

/-- The two real probability checks on gate lists for the prescribed
time and precision, with no conditions on their phases. -/
def Prepared (t ε : ℝ) (u v : ℕ) :=
  let k := segments L.scale t
  let a := Truncation.allowance k ε
  let r := Truncation.iterations a
  let h := Truncation.slots a
  let z := Truncation.bypass m q
  let R := L.rows (interval t k r)
  Loads (Truncation.compressed R z r h)
    (Truncation.vacant z.1 r h) (Truncation.vacant z r h) (code R z r h) u v

theorem canonical_prepared (h : Ready L t ε u v) : Prepared L t ε u v :=
  original h.1 h.2

include hp

theorem price (ht : 0 ≤ t) (hl : Prepared L t ε u v) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let r := Truncation.iterations a
    let h := Truncation.slots a
    let z := Truncation.bypass m q
    Realized d (workspace z r h k)
      (Truncation.simulate L ht ε).map (charge z n r h k u v) := by
  intro k a r h z
  let R := L.rows (interval t k r)
  have h₀ := short_interval t L.scale (segments_pos L.scale t)
    (Truncation.iterations_pos a) (segments_le L.scale t)
  have hw := L.short_weight (interval_nonneg ht k r) r h₀
  have hi := Truncation.identity_branch L (interval t k r)
  have hs := slots R z d hp.gate hi (by rfl) r h
  rw [Truncation.simulate,Truncation.schedule,run_replicate]
  exact loads_power d (tagged R z r h) hl hs
    (Truncation.compressed_pos R z hi r h) (Truncation.compressed_le R z h hw) k

/-- With arbitrary coherent probability preparations, only their two
recorded prices remain outside the target order of Remark 3. -/
theorem ordinary (ht : 0 ≤ t) (hs : 1 ≤ t*L.scale) (he : 0 < ε) (hu : ε ≤ 1)
    (hx : 1 < Real.log (t*L.scale/ε)) (h : Prepared L t ε u v) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let w := workspace (Truncation.bypass m q) (Truncation.iterations a)
      (Truncation.slots a) k
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        4*(multiplier n m q:ℝ)*Native.factor (t*L.scale) ε + k*(6*(u:ℝ)+3*v) ∧
      Circuit.discard (Native.output d w gs) = (Truncation.simulate L ht ε).map ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k a w
  obtain ⟨gs,hl,hq,hg,hm⟩ := price L d hp ht h
  refine ⟨gs,hl,hq,(Nat.cast_le.mpr hg).trans (priced n m q u v hs he hu hx),hm,?_⟩
  rw [hm]
  exact Truncation.simulate_bound L ht he

end Qatlib.Papers.LindbladSim16.MainResults.Completion
