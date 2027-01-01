/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Bound

@[expose] public section

/-!
# Full-diamond ordinary gate theorem with the two true preparation charges

The unconditional fallback uses dense auxiliary matrices. The separate
general-precision inequality makes explicit what remains to reach the
full bound in Remark 3.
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

/-- A full implementation always exists at the dense address price. -/
theorem always (t ε : ℝ) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let z := Truncation.bypass m q
    let B := bits z (Truncation.iterations a) (Truncation.slots a)
    Ready L t ε (denseCost B) (denseCost B) :=
  dense_prepare _ _ (Truncation.identity_branch L _) _ _

include hp

set_option synthInstance.maxSize 4096 in
/-- The program uses no data oracle. Its two auxiliary preparation
hypotheses concern the full physical layouts, including every stored
record and both check bits. -/
theorem ordinary (ht : 0 ≤ t) (hs : 1 ≤ t*L.scale) (he : 0 < ε) (hu : ε ≤ 1)
    (hx : 1 < Real.log (t*L.scale/ε)) (h : Ready L t ε u v) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let w := workspace (Truncation.bypass m q) (Truncation.iterations a)
      (Truncation.slots a) k
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        4*(multiplier n m q:ℝ)*factor (t*L.scale) ε + k*(6*(u:ℝ)+3*v) ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k a w
  obtain ⟨gs,hl,hq,hg,_,ha⟩ := simulate L d hp ht he h
  exact ⟨gs,hl,hq,(Nat.cast_le.mpr hg).trans (priced n m q u v hs he hu hx),ha⟩

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
