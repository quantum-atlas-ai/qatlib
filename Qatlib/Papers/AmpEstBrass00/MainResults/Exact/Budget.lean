/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Exact.Height
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.CountingOracleTransport
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.SearchStopping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Query and clock budgets of the three executed grids
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Exact

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open BHMTTh17 AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}


/-- Exact_Count makes two rough calls and one final count. -/
def bill (N : ℕ) (z : Rough N) : ℕ :=
  2 * exactCountM₀ N + rough N z

theorem ledger (hN : 0 < N) (S : Finset (Fin N)) :
    JointRecordOracleCostTransport (roughLaw hN S).prob
      (exactCountExecutedGrids N) (bill N) :=
  exactCount_oracle_cost_transport N S hN (rough_grid hN).1 (rough_valid N)

theorem lower (hN : 0 < N) (S : Finset (Fin N)) :
    5/6 * exactCountRough N S.card ≤
      (roughLaw hN S).expect (fun z => (bill N z:ℝ)) := by
  have hpos : 0 ≤ exactCountRough N S.card := Real.sqrt_nonneg _
  rw [mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (rough_success hN S) hpos)
  exact restrict_lower _ _ (fun _ => by positivity) fun z h =>
    h.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))

theorem upper (hN : 0 < N) (S : Finset (Fin N)) :
    (roughLaw hN S).expect (fun z => (bill N z:ℝ)) ≤
      1000 * exactCountRough N S.card := by
  let ok := fun x y : Fin (exactCountM₀ N) => rough_valid N (x,y)
  apply le_of_eq_of_le _ (bhmt_theorem17_exact_count N hN S (rough_grid hN).1 ok).2
  unfold roughLaw pairLaw FinDist.expect exactCountCostMass
  rw [Fintype.sum_prod_type]
  rfl

theorem space (hN : 0 < N) (z : Rough N) :
    exactCountSpaceBits N (rough N z) ≤ 4 * stateBits (N + 1) + 5 :=
  (clause11_endpoint N hN ∅).2.2.2 z.1 z.2

end Qatlib.Papers.AmpEstBrass00.MainResults.Exact
