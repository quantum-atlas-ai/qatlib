/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.VermOTOC18.GlobalProtocol.FiniteDesign

/-!
# Commuting readout in the finite global OTOC protocol

For [Vermersch et al., arXiv:1807.09087v2](https://arxiv.org/abs/1807.09087v2),
Eq. (1) and Fig. 1(b), the ordinary module consumes the measured trace ratio
and its positive normalization from the installed paper module.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.VermOTOC18Consumer

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.VermOTOC18.GlobalProtocol

/-- When the evolved readout commutes with the perturbation, the ideal
two-arm record law recovers the value one, as in §I and Fig. 1(b). -/
theorem commuting_otoc {S O : Type} [Fintype S] [Fintype O] {D : ℕ}
    (μ : FinDist S) (E : FinitePOVM O D) (score : O → ℝ)
    (u : S → Operator D) (hu : ∀ s, IsUnitaryMatrix (u s))
    (ρ : Operator D) (hρ : IsPureDensityOperator ρ)
    (design : HasProjectiveMoment μ (fun s => evolved (u s) ρ))
    (T V : Operator D) (hT : IsUnitaryMatrix T) (hV : IsUnitaryMatrix V)
    (hD : 0 < D)
    (hWh : (readoutObservable E score).IsHermitian)
    (hWt : (readoutObservable E score).trace = 0)
    (hWn : readoutObservable E score ≠ 0)
    (hcomm : Commute (Tᴴ * readoutObservable E score * T) V) :
    let p := forwardReadout E u hu ρ hρ T hT
    let q := forwardReadout E u hu ρ hρ (T * V) (unitary_mul T V hT hV)
    (sharedSettingPair μ p q).expect (fun z => score z.2.1 * score z.2.2) /
      (sharedSettingPair μ p p).expect (fun z => score z.2.1 * score z.2.2) = 1 := by
  have h := global_born_otoc μ E score u hu ρ hρ design T V hT hV hD hWh hWt hWn
  dsimp only at h ⊢
  let W := readoutObservable E score
  let A := Tᴴ * W * T
  have hp : Vᴴ * A * V = A := by
    rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc, hV.1, Matrix.one_mul]
  have hs : (A * A).trace = (W * W).trace := by
    have hs' : A * A = Tᴴ * (W * W) * T := by
      dsimp only [A]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T Tᴴ (W * T), hT.2, Matrix.one_mul]
    rw [hs', Matrix.trace_mul_cycle, hT.2, Matrix.one_mul]
  have hc : (A * (Vᴴ * A * V)).trace.re = (W * W).trace.re := by
    rw [hp, hs]
  have heq := h.1.trans (congrArg (fun z : ℝ => z / ((D : ℝ) * ((D : ℝ) + 1))) hc)
  rw [heq, ← h.2.1]
  exact div_self (ne_of_gt h.2.2.1)

end QatlibTests.VermOTOC18Consumer
