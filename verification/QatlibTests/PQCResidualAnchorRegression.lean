/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ResidualAnchor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! Literal anchor contracts and an actual nonflat, complex source.
The original guess has zero correct mass; rejection stays explicit.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

namespace QatlibTests.PQCResidualAnchorStrict
open Qatlib.Foundations.PureStateMath Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic
open scoped BigOperators Classical

/-- Original complete source consumer or boundary fixture for `source_contract_1`; original hypotheses are retained. -/
theorem source_contract_1 : ∀ {K G C J : Type} [AddGroup K] [Fintype K] [DecidableEq K]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype C] [DecidableEq C] [Fintype J] [Nonempty J]
    (f : K → G × C) (guess : G × C → K) (anchor : C → J → K)
    (ψ : QState K) (kept : Finset C),
    (f 0).2 ∉ kept →
    (∀ c ∈ kept, ∀ j, (f (anchor c j)).2 = c) →
    (∀ c ∈ kept, Function.Injective (anchor c)) →
    (∀ c ∈ kept, ∀ k, (f k).2 = c → ∃ j, anchor c j = k) →
    ∀ η : AddChar G ℂ,
    (MeasureProb (pqcResidualFourierState f guess ψ)
      ({η} ×ˢ (kept ×ˢ Finset.univ)))^2 ≤
      ((Fintype.card J : ℝ)/(Fintype.card G : ℝ)) *
      (∑ k, if (f k).2 ∈ kept then BornProb ψ k else 0) *
      ((Fintype.card J : ℝ)⁻¹ * ∑ j : J,
        MeasureProb (pqcResidualFourierState f
          (pqcResidualAnchorGuess f guess anchor j) ψ)
          ({η} ×ˢ (kept ×ˢ {0}))) := by
  intro K G C J _ _ _ _ _ _ _ _ _ _ f guess anchor ψ kept hz hc hi hs η
  simpa only [pqcResidualAcceptedReadoutMass, pqcResidualAcceptedMass,
    pqcResidualAnchorMeanGoodReadout, pqc_residual_anchor_good_readout_measure] using
    pqc_residual_anchor_readout_conversion f guess anchor ψ kept hz hc hi hs η

abbrev K := ZMod 2 × ZMod 2
abbrev G := ZMod 2
abbrev C := Fin 2
abbrev J := ZMod 2

def f (k : K) : G × C := (k.2, if k.1 = 1 then 1 else 0)
def guess (l : G × C) : K := (0,l.1)
def anchor (_ : C) (j : J) : K := (1,j)
def kept : Finset C := {1}
noncomputable def source (k : K) : ℂ :=
  if k = (0,0) then 2/3 else
  if k = (1,0) then 2/3 else
  if k = (1,1) then Complex.I/3 else 0

/-- Original complete source consumer or boundary fixture for `univK`; original hypotheses are retained. -/
private theorem univK : (Finset.univ : Finset K) = {(0,0),(0,1),(1,0),(1,1)} := by decide

/-- Original complete source consumer or boundary fixture for `source_born`; original hypotheses are retained. -/
theorem source_born (k : K) : BornProb source k =
    if k = (0,0) ∨ k = (1,0) then (4/9 : ℝ) else
      if k = (1,1) then 1/9 else 0 := by
  rcases k with ⟨a,b⟩
  fin_cases a <;> fin_cases b
  · change ‖(2/3 : ℂ)‖^2 = (4/9 : ℝ)
    norm_num
  · change ‖(0 : ℂ)‖^2 = (0 : ℝ)
    norm_num
  · change ‖(2/3 : ℂ)‖^2 = (4/9 : ℝ)
    norm_num
  · change ‖Complex.I/3‖^2 = (1/9 : ℝ)
    norm_num [norm_div]

/-- Original complete source consumer or boundary fixture for `source_normalized`; original hypotheses are retained. -/
theorem source_normalized : Normalized source := by
  change (∑ k : K, BornProb source k) = 1
  rw [univK]
  norm_num [source_born]

/-- Original complete source consumer or boundary fixture for `zero_rejected`; original hypotheses are retained. -/
theorem zero_rejected : (f 0).2 ∉ kept := by decide

/-- Original complete source consumer or boundary fixture for `anchor_code`; original hypotheses are retained. -/
theorem anchor_code : ∀ c ∈ kept, ∀ j, (f (anchor c j)).2 = c := by
  intro c hc j
  have hc1 : c = 1 := by simpa [kept] using hc
  subst c
  simp [f, anchor]

/-- Original complete source consumer or boundary fixture for `anchor_injective`; original hypotheses are retained. -/
theorem anchor_injective : ∀ c ∈ kept, Function.Injective (anchor c) := by
  intro c _ j j' h
  exact congrArg Prod.snd h

/-- Original complete source consumer or boundary fixture for `anchor_cover`; original hypotheses are retained. -/
theorem anchor_cover : ∀ c ∈ kept, ∀ k, (f k).2 = c → ∃ j, anchor c j = k := by
  intro c hc ⟨a,b⟩ hk
  have hc1 : c = 1 := by simpa [kept] using hc
  subst c
  fin_cases a <;> simp_all [f, anchor]

/-- Original complete source consumer or boundary fixture for `original_correct_zero`; original hypotheses are retained. -/
theorem original_correct_zero : pqcResidualCorrectMass f guess source kept = 0 := by
  unfold pqcResidualCorrectMass
  rw [univK]
  norm_num [f, guess, kept]

/-- Original complete source consumer or boundary fixture for `accepted_source_mass`; original hypotheses are retained. -/
theorem accepted_source_mass : pqcResidualAcceptedMass f source kept = 5/9 := by
  unfold pqcResidualAcceptedMass
  rw [univK]
  norm_num [f, kept, source_born]

/-- Original complete source consumer or boundary fixture for `genuinely_nonflat`; original hypotheses are retained. -/
theorem genuinely_nonflat : BornProb source (1,0) ≠ BornProb source (1,1) := by
  norm_num [source_born]

/-- Original complete source consumer or boundary fixture for `nonzero_rejected_source`; original hypotheses are retained. -/
theorem nonzero_rejected_source : BornProb source (0,0) = 4/9 := by
  norm_num [source_born]

/-- Original complete source consumer or boundary fixture for `actual_conversion`; original hypotheses are retained. -/
theorem actual_conversion (η : AddChar G ℂ) :
    (MeasureProb (pqcResidualFourierState f guess source)
      ({η} ×ˢ (kept ×ˢ Finset.univ)))^2 ≤
      (5/9 : ℝ) * ((2 : ℝ)⁻¹ * ∑ j : J,
        MeasureProb (pqcResidualFourierState f
          (pqcResidualAnchorGuess f guess anchor j) source)
          ({η} ×ˢ (kept ×ˢ {0}))) := by
  have h := pqc_residual_anchor_readout_conversion f guess anchor source kept
    zero_rejected anchor_code anchor_injective anchor_cover η
  simpa [pqcResidualAcceptedReadoutMass, accepted_source_mass,
    pqcResidualAnchorMeanGoodReadout, pqc_residual_anchor_good_readout_measure,
    J, G, ZMod.card] using h

/-- Original complete source consumer or boundary fixture for `source_contract_2`; original hypotheses are retained. -/
theorem source_contract_2 {K G C J : Type} [AddGroup K] [Fintype K] [DecidableEq K]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype C] [DecidableEq C] [Fintype J] [Nonempty J]
    (f : K → G × C) (guess : G × C → K) (anchor : C → J → K)
    (ψ : QState K) (η : AddChar G ℂ) :
    (MeasureProb (pqcResidualFourierState f guess ψ)
      ({η} ×ˢ ((∅ : Finset C) ×ˢ Finset.univ)))^2 ≤
      ((Fintype.card J : ℝ)/(Fintype.card G : ℝ)) *
      (∑ k, if (f k).2 ∈ (∅ : Finset C) then BornProb ψ k else 0) *
      ((Fintype.card J : ℝ)⁻¹ * ∑ j : J,
        MeasureProb (pqcResidualFourierState f
          (pqcResidualAnchorGuess f guess anchor j) ψ)
          ({η} ×ˢ ((∅ : Finset C) ×ˢ {0}))) := by
  simpa only [pqcResidualAcceptedReadoutMass, pqcResidualAcceptedMass,
    pqcResidualAnchorMeanGoodReadout, pqc_residual_anchor_good_readout_measure] using
    pqc_residual_anchor_readout_conversion f guess anchor ψ ∅ (by simp)
      (by simp) (by simp) (by simp) η

end QatlibTests.PQCResidualAnchorStrict

namespace QatlibTests.PQCResidualAnchorStrict
open Qatlib.Foundations.PureStateMath Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic
open scoped BigOperators Classical

/-- Original complete source consumer or boundary fixture for `source_contract_3`; original hypotheses are retained. -/
theorem source_contract_3 : ∀ {K G C J : Type} [AddGroup K] [Fintype K] [DecidableEq K]
    [Fintype G] [DecidableEq G]
    [Fintype C] [DecidableEq C] [Fintype J]
    (f : K → G × C) (guess : G × C → K) (anchor : C → J → K)
    (ψ : QState K) (kept : Finset C),
    (f 0).2 ∉ kept →
    (∀ c ∈ kept, ∀ j, (f (anchor c j)).2 = c) →
    (∀ c ∈ kept, Function.Injective (anchor c)) →
    (∀ c ∈ kept, ∀ k, (f k).2 = c → ∃ j, anchor c j = k) →
    (Fintype.card J : ℝ)⁻¹ * ∑ j : J,
      (∑ k, if (f k).2 ∈ kept ∧ pqcResidualAnchorGuess f guess anchor j (f k) = k
        then BornProb ψ k else 0) =
    (Fintype.card J : ℝ)⁻¹ * ∑ c ∈ kept, ∑ r : K,
      ((Finset.univ.filter fun y : G => f (r+guess (y,c)) = (y,c)).card : ℝ) *
        ∑ y : G, BornProb (pqcResidualState f guess ψ) ((y,c),r) := by
  intro K G C J _ _ _ _ _ _ _ _ f guess anchor ψ kept hz hc hi hs
  exact pqc_residual_anchor_mean_correct_rows f guess anchor ψ kept hz hc hi hs

/-- Original complete source consumer or boundary fixture for `anchored_correct_mass`; original hypotheses are retained. -/
theorem anchored_correct_mass (j : J) :
    pqcResidualCorrectMass f (pqcResidualAnchorGuess f guess anchor j) source kept = 5/9 := by
  unfold pqcResidualCorrectMass
  rw [univK]
  fin_cases j <;>
    norm_num [pqcResidualAnchorGuess,pqcResidualAnchorOffset,f,guess,anchor,kept,source_born,
      sub_self, zero_add, Prod.mk_add_mk, Prod.mk_sub_mk]

/-- Original complete source consumer or boundary fixture for `source_contract_4`; original hypotheses are retained. -/
theorem source_contract_4 (η : AddChar G ℂ) :
    MeasureProb (pqcResidualFourierState f guess source)
      ({η} ×ˢ (kept ×ˢ Finset.univ)) ≤ (5/9 : ℝ) := by
  have h := pqc_residual_anchor_readout_le_mean_correct f guess anchor source kept
    zero_rejected anchor_code anchor_injective anchor_cover η
  simpa [pqcResidualAcceptedReadoutMass,anchored_correct_mass,J,G,ZMod.card] using h

end QatlibTests.PQCResidualAnchorStrict
