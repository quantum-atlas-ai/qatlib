/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AmpEstBrass00.OffGridQPE.SourceSearchCost
import Qatlib.Papers.AmpEstBrass00.OffGridQPE.EstimationAccess

set_option warningAsError true

namespace QatlibTests.Papers.AmpEstBrass00

open Matrix
open scoped ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpEstBrass00.OffGridQPE

/-- An initially marked seed has positive search mass under identity preparation. -/
private theorem identity_seed_marked :
    MeasureProb (preparedAAState (1 : Matrix Bool Bool ℂ) false) {false} = 1 := by
  rw [show preparedAAState (1 : Matrix Bool Bool ℂ) false = Ket false by simp [preparedAAState]]
  simp [MeasureProb, BornProb, Qatlib.Foundations.PureStateMath.Ket]

/-- The unit-density example instantiates both sides of the unbounded marking-cost bound. -/
example :
    ENNReal.ofReal (1 / 3) ≤ sourceStopLedgerExpectation (1 : Matrix Bool Bool ℂ)
      ((unitaryGroup Bool ℂ).one_mem) false {false} ledger2 ∧
    sourceStopLedgerExpectation (1 : Matrix Bool Bool ℂ)
      ((unitaryGroup Bool ℂ).one_mem) false {false} ledger2 ≤ ENNReal.ofReal 400 := by
  have h := source_search_stops_with_cost (1 : Matrix Bool Bool ℂ)
    ((unitaryGroup Bool ℂ).one_mem) false {false} (by rw [identity_seed_marked]; norm_num)
  exact ⟨by simpa [identity_seed_marked] using h.2.1,
    by simpa [identity_seed_marked] using h.2.2.1.trans h.2.2.2.1⟩

/-- A two-label grid executes two forward preparations, one inverse and one controlled mark. -/
example :
    aeForwardAccesses (aeAccessWord (I := Bool) 2) = 2 ∧
    aeBackwardAccesses (aeAccessWord (I := Bool) 2) = 1 ∧
    QueryCount (countedAECircuit 2 (1 : Matrix Bool Bool ℂ) false) = 1 := by
  have h := estimation_accuracy_and_access_counts 2 (by decide)
    (1 : Matrix Bool Bool ℂ) false {false} ((unitaryGroup Bool ℂ).one_mem) 2 (by decide)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

end QatlibTests.Papers.AmpEstBrass00
