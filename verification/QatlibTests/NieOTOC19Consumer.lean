/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.NieOTOC19.Correlation
public import Qatlib.Papers.NieOTOC19.Refocusing
import Mathlib.Tactic.NormNum

/-!
# Independent consumers for the NMR randomized OTOC model

The first check uses the actual Born readout and geometric normalization.
The two pulse checks use the exact ideal signs and the reported parameters.
-/

@[expose] public section

namespace QatlibTests.NieOTOC19Consumer

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.VermOTOC18.GlobalProtocol
open Qatlib.Papers.NieOTOC19.Correlation
open Qatlib.Papers.NieOTOC19.Refocusing

/-- The paper's geometrically normalized ideal correlation is the normalized
operator trace under the exact global second-moment assumptions. -/
theorem use_correlation {S O : Type} [Fintype S] [Fintype O] {D : ℕ}
    (μ : FinDist S) (E : FinitePOVM O D) (score : O → ℝ)
    (u : S → Operator D) (hU : ∀ s, IsUnitaryMatrix (u s))
    (ρ : Operator D) (hρ : IsPureDensityOperator ρ)
    (design : HasProjectiveMoment μ (fun s => evolved (u s) ρ))
    (T V : Operator D) (hT : IsUnitaryMatrix T) (hV : IsUnitaryMatrix V)
    (hD : 0 < D)
    (hWh : (readoutObservable E score).IsHermitian)
    (hWt : (readoutObservable E score).trace = 0)
    (hWn : readoutObservable E score ≠ 0) :
    let p := forwardReadout E u hU ρ hρ T hT
    let q := forwardReadout E u hU ρ hρ (T * V) (unitary_mul T V hT hV)
    let W := readoutObservable E score
    let A := Tᴴ * W * T
    ((geometricCorrelation μ p q score : ℝ) : ℂ) =
      (A * (Vᴴ * A * V)).trace / (W * W).trace :=
  (ideal_geometric_correlation μ E score u hU ρ hρ design T V hT hV hD hWh hWt hWn).2.2

/-- At half-window separation the ideal average pair term vanishes. -/
theorem use_half_window : pairSignedDuration 1 (1 / 2) 0 = 0 :=
  half_window_pair_coupling.1

/-- The distinct offsets of the third and fourth sites in Fig. 2 give
different echo coefficients at the displayed pulse time in Eq. (12). -/
theorem use_fourth_offset :
    echoAngle 25145 (1223 / 100) (717 / 100) ≠
      18495 * (2 * (717 / 100) - 1223 / 100) :=
  fourth_offset_required _ _ _ _ (by norm_num) (by norm_num)

/-- The two-spin restriction distinguishes the printed repeated-site
factor from the coupling of distinct sites in Eq. (6). -/
theorem use_repeated_site :
    pairSiteZ true * pairSiteZ true ≠ pairSiteZ true * pairSiteZ false :=
  repeated_site_term_ne_pair

end QatlibTests.NieOTOC19Consumer
