/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Exact.Precision
public import Qatlib.Papers.AmpEstBrass00.MainResults.Exact.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 17 over every count, including both endpoints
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


/-- Every permissible rounding succeeds on the same good event, and
both query constants remain uniform right up to t=0 and t=N. -/
theorem theorem17 (hN : 0 < N) (S : Finset (Fin N))
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d) :
    let p := roughLaw hN S
    let L := sqrt (((S.card:ℝ)+1)*((N:ℝ)-S.card+1))
    2/3 < p.expect (conditional hN S d) ∧
    5/6 * L ≤ p.expect (fun z => (bill N z:ℝ)) ∧
    p.expect (fun z => (bill N z:ℝ)) ≤ 1000 * L ∧
    (∀ z : Rough N, exactCountSpaceBits N (rough N z) ≤ 4 * stateBits (N+1) + 5) ∧
    JointRecordOracleCostTransport p.prob (exactCountExecutedGrids N) (bill N) := by
  intro p L
  exact ⟨exact_success hN S hd,lower hN S,upper hN S,space hN,ledger hN S⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Exact
