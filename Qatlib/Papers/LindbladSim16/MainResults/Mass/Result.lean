/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Counts
public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Schedule

@[expose] public section

/-!
# A sparse probability test suffices for the full simulation ledger
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mass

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


open Qatlib.Papers.LindbladSim16.MainResults.Truncation (compressed vacant bypass)

variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : Native.ProductLists d L)
  {h : ℕ} {t ε : ℝ}

set_option synthInstance.maxSize 4096

/-- Coherent gate lists with their prices. The two tests require only
probabilities computed on occupied positions and scalar count sums. -/
def Check (t : ℝ) (r h u v : ℕ) :=
  let z := bypass m q
  let e := code (L.rows t) z r h
  ∃ B P : Matrix (LabelPair z r h) (LabelPair z r h) ℂ,
    Compiles e B u ∧ Compiles e P v ∧
    (∀ j x, ‖B x (j,vacant z r h)‖^2 = indicator L t j x) ∧
    (∀ x, ‖P x (vacant z.1 r h,vacant z r h)‖^2 = purifier L t x)

theorem check_iff (ht : 0 ≤ t) :
    Check L t r h u v ↔
      Completion.Loads (compressed (L.rows t) (bypass m q) r h)
        (vacant (bypass m q).1 r h) (vacant (bypass m q) r h)
        (code (L.rows t) (bypass m q) r h) u v := by
  simp only [Check,Completion.Loads,indicator_eq L ht,purifier_eq L ht]

/-- Gate prices for the two sparse distributions in each segment. -/
def Prices (t ε : ℝ) (u v : ℕ) :=
  let k := segments L.scale t
  let a := Truncation.allowance k ε
  let r := Truncation.iterations a
  Check L (interval t k r) r (Truncation.slots a) u v

theorem prices_iff (ht : 0 ≤ t) :
    Prices L t ε u v ↔ Completion.Prepared L t ε u v :=
  check_iff L (interval_nonneg ht _ _)

include hp in
/-- All physical gates, including the two supplied preparations, are
charged. The discarded channel is exactly the compressed simulator. -/
theorem ordinary (ht : 0 ≤ t) (hs : 1 ≤ t*L.scale) (he : 0 < ε) (hu : ε ≤ 1)
    (hx : 1 < Real.log (t*L.scale/ε)) (hc : Prices L t ε u v) :
    let k := segments L.scale t
    let a := Truncation.allowance k ε
    let w := workspace (bypass m q) (Truncation.iterations a)
      (Truncation.slots a) k
    ∃ gs : List (ReflectionGate (w+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        4*(multiplier n m q:ℝ)*Native.factor (t*L.scale) ε + k*(6*(u:ℝ)+3*v) ∧
      Circuit.discard (Native.output d w gs) = (Truncation.simulate L ht ε).map ∧
      finiteDiamondNorm (Circuit.discard (Native.output d w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε :=
  Completion.ordinary L d hp ht hs he hu hx ((prices_iff L ht).mp hc)

end Qatlib.Papers.LindbladSim16.MainResults.Mass
