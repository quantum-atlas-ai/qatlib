/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BayesianPDEAn26.LossBounds.InterferenceReadout
public import Qatlib.Papers.BayesianPDEAn26.LossBounds.ShotTails
import Mathlib.Tactic.Linarith

/-! Independent consumers of the projected physical loss and the finite-shot
normalized loss in [AnLiTangXiong2026], Eqs. (3.3)–(3.6) and Lemma 4.3. -/

@[expose] public section
noncomputable section

namespace QatlibTests.BayesianPdeLoss

open MeasureTheory
open Qatlib.Papers.BayesianPDEAn26.LossBounds (empiricalFreq estLoss sampleMeasure)
open Qatlib.Papers.BayesianPDEAn26.LossBounds
open scoped ComplexInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The physical loss uses the Born weights of the actual interference and projection
operations and the known physical norm scales. -/
theorem scaled_loss (prep solve obs : E ≃ₗᵢ[ℂ] E) (z : E) (hz : ‖z‖ = 1)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (hobs : obs z ∈ K)
    (solverScale obsScale : ℝ) :
    let v := solve (prep z)
    let pH := ‖(testBranches prep solve obs z).1‖ ^ 2
    let pS := (⟪v, K.starProjection v⟫).re
    ‖obsScale • obs z - solverScale • K.starProjection v‖ ^ 2 =
      obsScale ^ 2 + solverScale ^ 2 * pS - 2 * obsScale * solverScale * (2 * pH - 1) :=
  physical_loss_readout prep solve obs z hz K hobs solverScale obsScale

/-- The same circuit readouts supply the exact Born parameters for the finite
sample theorem, with positive projection frequency and bounded loss error on
the one confidence event. -/
theorem measured_loss_confidence (prep solve obs : E ≃ₗᵢ[ℂ] E) (z : E) (hz : ‖z‖ = 1)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (hobs : obs z ∈ K)
    (hpos : 0 < ‖K.starProjection (solve (prep z))‖)
    (ε ρ : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (nH nS : ℕ)
    (budgetH : 128 * Real.log (4 / ρ) / ((⟪solve (prep z),
      K.starProjection (solve (prep z))⟫).re * ε ^ 2) ≤ nH)
    (budgetS : 192 * Real.log (4 / ρ) / ((⟪solve (prep z),
      K.starProjection (solve (prep z))⟫).re * ε ^ 2) ≤ nS) :
    let v := solve (prep z)
    let pH := ‖(testBranches prep solve obs z).1‖ ^ 2
    let pS := (⟪v, K.starProjection v⟫).re
    1 - ρ ≤ (sampleMeasure pH pS nH nS).real
      {ω | 0 < empiricalFreq ω.2 ∧
        |estLoss (empiricalFreq ω.1) (empiricalFreq ω.2) -
          ‖obs z - ‖K.starProjection v‖⁻¹ • K.starProjection v‖ ^ 2| ≤ ε} := by
  dsimp only
  let v := solve (prep z)
  let pH := ‖(testBranches prep solve obs z).1‖ ^ 2
  let pS := (⟪v, K.starProjection v⟫).re
  have hpH0 : 0 ≤ pH := sq_nonneg _
  have hnorm : ‖K.starProjection v‖ ≤ 1 := by
    calc
      ‖K.starProjection v‖ ≤ ‖v‖ := K.norm_starProjection_apply_le v
      _ = 1 := by change ‖solve (prep z)‖ = 1; rw [solve.norm_map, prep.norm_map, hz]
  have hpS0 : 0 < pS := by
    change 0 < (⟪v, K.starProjection v⟫).re
    rw [projection_probability]
    exact pow_pos hpos 2
  have hpS1 : pS ≤ 1 := by
    change (⟪v, K.starProjection v⟫).re ≤ 1
    rw [projection_probability]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (one_pow _)
  have hr : Real.sqrt pS ≤ 1 := by
    change Real.sqrt (⟪v, K.starProjection v⟫).re ≤ 1
    rw [projection_probability, Real.sqrt_sq (norm_nonneg _)]
    exact hnorm
  obtain ⟨hCS, hLoss⟩ := normalized_loss_readout prep solve obs z hz K hobs hpos
  change |2 * pH - 1| ≤ Real.sqrt pS at hCS
  have hpH1 : pH ≤ 1 := by linarith [(abs_le.mp hCS).2.trans hr]
  have h := normalized_loss_confidence pH pS ε ρ hpH0 hpH1 hpS0 hpS1 hε0 hε1
    hρ0 hρ1 hCS nH nS budgetH budgetS
  change estLoss pH pS = _ at hLoss
  rwa [hLoss] at h

end QatlibTests.BayesianPdeLoss
