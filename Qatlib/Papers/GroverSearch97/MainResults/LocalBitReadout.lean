/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch97.MainResults.LocalBitSearch

@[expose] public section

/-!
# Born probability of local bit search

[Grover1997], Steps (ii)–(iii). The initialized bit-query circuit
has the same success probability as its phase-search state.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SearchStopping.KnownCount

open Qatlib.Papers.GroverSearch97.MainResults

namespace Qatlib.Papers.GroverSearch97.MainResults

/-- The source data-register measurement is the exact marked-state Born probability of
the same compiled bit-query word, for every scheduled iteration count. -/
theorem local_bit_search_readout (n k : ℕ) (w : Reg n) :
    MeasureProb (Run (localMembershipOracle n w) (localBitSearch n k) (localBitInput n))
        (localBitReadout n w) =
      MeasureProb (GroverState {w} k) {w} := by
  classical
  rw [(local_bit_search_run n k w).1, localBitReadout,
    measureProb_tensorState_left normalized_minus]
  have hs := Qatlib.Papers.GroverSearch96.MainResults.local_source_readout n k ({w} : Finset (Reg n))
  simp only [Finset.mem_singleton] at hs
  rw [(Qatlib.Papers.GroverSearch96.MainResults.local_source_grover_state_and_cost n k {w}).1]
    at hs
  exact hs

end Qatlib.Papers.GroverSearch97.MainResults
