/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Strike.Reporting
public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Search

@[expose] public section

/-!
# Striking out solutions does not change the underlying data oracle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount

open Qatlib.Papers.QSearchBoyer96.MainResults.Table
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SparseEvo.RowOracle

variable {b : ℕ} (M : Finset (Fin N)) (v : BitVec b)

/-- This comparison uses only the word just fetched and the classical set
already recorded by the enumeration algorithm. -/
def masked (i : Fin N) (w : BitVec b) := decide (i ∉ M ∧ w = v)

/-- A solution is active exactly until its first verified report. -/
theorem residual (T : Fin N → BitVec b) :
    PhaseOracle (fun i => masked M v i (T i)) = SetOracle (hits T v \ M) := by
  unfold SetOracle
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [masked,decide_eq_true_iff,Finset.mem_sdiff,member,and_comm]

/-- The masked word uses the same data table and a new fixed comparison.
Its length parameter j is the randomly chosen iteration count. -/
def attempt (j : ℕ) := compile (masked M v) (SearchCircuit (Fin N) j)

/-- The measurement state before checking the reported address. -/
def measured (j : ℕ) (T : Fin N → BitVec b) :=
  Run (fetch T) (attempt M v j) (clean b (Uniform (Fin N)))

theorem measured_eq (j : ℕ) (T : Fin N → BitVec b) :
    measured M v j T = clean b (SearchState (hits T v \ M) j) := by
  rw [measured,attempt,run,residual]
  rfl

/-- Arbitrary output events before the separate verification. -/
theorem event (j : ℕ) (T : Fin N → BitVec b) (E : Finset (Fin N)) :
    MeasureProb (measured M v j T) (E ×ˢ Finset.univ) =
      MeasureProb (SearchState (hits T v \ M) j) E := by
  rw [measured_eq,clean,measureProb_tensorState_left (normalized_ket _)]

/-- Verification reads T once on the already measured address. -/
theorem verification (T : Fin N → BitVec b) (i : Fin N) :
    Run (fetch T) [Step.query] (Ket (i,0)) = Ket (i,T i) := by
  rw [Run,Run,fetch,applyGate_permMatrix_ket (xor_lookup_twice T),xor_lookup_clean]

/-- The check and the Grover word account for exactly 2j+1 data lookups,
the charge used by the terminal trace clock. -/
theorem lookup_count (hN : 0 < N) (j : ℕ) :
    IsUnitaryCircuit (attempt M v j) ∧
    QueryCount (attempt M v j) +
      QueryCount ([Step.query] : Circuit (Fin N × BitVec b)) = 2*j+1 := by
  refine ⟨unitary _ _ (isUnitaryCircuit_groverCircuit (by simpa) _),?_⟩
  rw [attempt,(counts _ _).1,SearchCircuit,queryCount_groverCircuit]
  rfl

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
