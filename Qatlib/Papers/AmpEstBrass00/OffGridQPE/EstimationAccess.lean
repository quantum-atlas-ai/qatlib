/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.ComparativeStrictBounds

/-!
# Accuracy and access costs of amplitude estimation

Theorem 12 of [BrassardEtAl2002] concerns the same experimental output whose access word
contains preparation, inverse preparation and controlled marking. The counts below are at
the ideal-access and macro-gate level.
-/

@[expose] public section

namespace Qatlib.Papers.AmpEstBrass00.OffGridQPE

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The counted estimation circuit gives the strict source accuracy guarantee and executes
`M` forward preparations (including initialization), `M - 1` inverse preparations, and
`M - 1` controlled marks. Its total gate count is measured in macros. -/
theorem estimation_accuracy_and_access_counts {I : Type} [Fintype I] [DecidableEq I]
    (M : ℕ) (hM : 2 ≤ M) (A : Matrix I I ℂ) (j : I) (S : Finset I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (k : ℕ) (hk : 2 ≤ k) :
    let a := MeasureProb (preparedAAState A j) S
    (1 - 1 / (2 * ((k : ℝ) - 1)) <
      ∑ z ∈ Finset.univ.filter (fun z : Fin M =>
        |aeEstimate M z - a| ≤ 2 * Real.pi * (k : ℝ) * Real.sqrt (a * (1 - a)) / M +
          (k : ℝ) ^ 2 * Real.pi ^ 2 / (M : ℝ) ^ 2), (aeLaw M A j S hA hM).prob z) ∧
    aeForwardAccesses (aeAccessWord (I := I) M) = M ∧
    aeBackwardAccesses (aeAccessWord (I := I) M) = M - 1 ∧
    QueryCount (countedAECircuit M A j) = M - 1 ∧
    GateCount (countedAECircuit M A j) = 5 * (M - 1) + 3 := by
  have hm : 0 < M := by omega
  have hword := prepared_ae_separate_access_counts (I := I) M hm
  have hcircuit := prepared_ae_access_ledger M hm A j
  exact ⟨preparedAeWindow_strict M A j S hM hA k hk, hword.1, hword.2.1,
    hcircuit.1, hcircuit.2.1⟩

end Qatlib.Papers.AmpEstBrass00.OffGridQPE
