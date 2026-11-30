/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ResidualReadout
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic

/-! Literal readout contracts and a normalized complex source with a real
rejection branch, noninjective accepted labels and an incorrect inverse. -/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources Matrix
open scoped BigOperators

namespace QatlibTests.PQCResidualReadoutRegression

/-- Original complete source consumer or boundary fixture for `source_contract_1`; original hypotheses are retained. -/
theorem source_contract_1 : ∀ {K G C : Type} [AddGroup K] [Fintype K] [DecidableEq K]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype C] [DecidableEq C]
    (f : K → G × C) (guess : G × C → K) (ψ : QState K),
    Normalized ψ → Normalized (pqcResidualFourierState f guess ψ) := by
  exact @pqc_residual_fourier_state_normalized

/-- Original complete source consumer or boundary fixture for `source_contract_2`; original hypotheses are retained. -/
theorem source_contract_2 : ∀ {K G C : Type} [AddGroup K] [Fintype K] [DecidableEq K]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq C]
    (f : K → G × C) (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (amp : C → ℂ) (η : AddChar G ℂ),
    (∀ k, (f k).2 ∈ kept → ψ k = amp (f k).2 * η (f k).1) →
    pqcResidualGoodReadoutMass f guess ψ kept η =
      (Fintype.card G : ℝ)⁻¹ * ∑ c ∈ kept,
        ‖amp c‖^2 * ((Finset.univ.filter fun y => f (guess (y,c)) = (y,c)).card : ℝ)^2 := by
  exact @pqc_residual_good_readout_formula

/-- Original complete source consumer or boundary fixture for `source_contract_3`; original hypotheses are retained. -/
theorem source_contract_3 : ∀ {K G C : Type} [AddGroup K] [Fintype K] [DecidableEq K]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype C] [DecidableEq C]
    (f : K → G × C) (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (amp : C → ℂ) (η : AddChar G ℂ),
    Normalized ψ →
    (∀ k, (f k).2 ∈ kept → ψ k = amp (f k).2 * η (f k).1) →
    ∀ ell : ℕ,
    (∀ c ∈ kept, (Finset.univ.filter fun k => (f k).2 = c).card = ell) →
    (ell : ℝ) / Fintype.card G *
      (∑ k, if (f k).2 ∈ kept ∧ guess (f k) = k then BornProb ψ k else 0)^2 ≤
      MeasureProb (pqcResidualFourierState f guess ψ) ({η} ×ˢ (kept ×ˢ Finset.univ)) := by
  exact @pqc_residual_fourier_recall_lower

noncomputable def reference : AddChar (ZMod 2) ℂ :=
  AddChar.zmodAddEquiv (1 : ZMod 2)

def labels (k : ZMod 5) : ZMod 2 × Bool :=
  ((k.val : ZMod 2), decide (k≠4))

def wrongGuess (l : ZMod 2 × Bool) : ZMod 5 :=
  if l.2 then if l.1=0 then 0 else 4 else 0

noncomputable def amp (_ : Bool) : ℂ := (3/10)*Complex.I

noncomputable def source (k : ZMod 5) : ℂ :=
  if k=4 then 4/5 else amp true * reference (labels k).1

/-- Original complete source consumer or boundary fixture for `flat_accepted`; original hypotheses are retained. -/
theorem flat_accepted : ∀ k, (labels k).2 ∈ ({true} : Finset Bool) →
    source k = amp (labels k).2 * reference (labels k).1 := by
  intro k hk
  have hk4 : k≠4 := by
    intro he
    subst k
    norm_num [labels] at hk
  simp [source,amp,hk4]

/-- Original complete source consumer or boundary fixture for `accepted_card`; original hypotheses are retained. -/
theorem accepted_card : ∀ c ∈ ({true} : Finset Bool),
    (Finset.univ.filter fun k : ZMod 5 => (labels k).2 = c).card = 4 := by
  intro c hc
  have he : c=true := by simpa using hc
  subst c
  decide

/-- Original complete source consumer or boundary fixture for `source_normalized`; original hypotheses are retained. -/
theorem source_normalized : Normalized source := by
  have hnorm (k : ZMod 5) : ‖source k‖^2 =
      if k=4 then (16/25 : ℝ) else 9/100 := by
    by_cases hk : k=4
    · subst k
      norm_num [source]
    · simp only [source,ite_eq_right hk,norm_mul,AddChar.norm_apply,mul_one]
      norm_num [amp,Complex.norm_mul]
  unfold Normalized
  simp_rw [hnorm]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul]
  norm_num [show (Finset.univ.filter fun k : ZMod 5 => k=4).card=1 from by decide,
    show (Finset.univ.filter fun k : ZMod 5 => ¬k=4).card=4 from by decide]

/-- Original complete source consumer or boundary fixture for `source_contract_4`; original hypotheses are retained. -/
theorem source_contract_4 : reference ≠ 0 := by
  intro h
  change AddChar.zmodAddEquiv (1 : ZMod 2) = 0 at h
  have hz : (0 : AddChar (ZMod 2) ℂ) = AddChar.zmodAddEquiv (0 : ZMod 2) :=
    (map_zero AddChar.zmodAddEquiv).symm
  exact (by decide : (1 : ZMod 2)≠0) (AddChar.zmodAddEquiv.injective (h.trans hz))

/-- Original complete source consumer or boundary fixture for `source_contract_5`; original hypotheses are retained. -/
theorem source_contract_5 : ¬Function.Injective labels := by
  intro h
  have he : labels 0=labels 2 := by decide
  have hz := h he
  exact (by decide : (0 : ZMod 5)≠2) hz

/-- Original complete source consumer or boundary fixture for `source_contract_6`; original hypotheses are retained. -/
theorem source_contract_6 : wrongGuess (labels 1) ≠ (1 : ZMod 5) := by decide

/-- Original complete source consumer or boundary fixture for `good_labels`; original hypotheses are retained. -/
theorem good_labels : pqcResidualGoodLabels labels wrongGuess true = {0} := by
  simpa only [pqcResidualGoodLabels] using
    (by decide : (Finset.univ.filter fun y : ZMod 2 =>
      labels (wrongGuess (y,true)) = (y,true)) = {0})

/-- Original complete source consumer or boundary fixture for `source_contract_7`; original hypotheses are retained. -/
theorem source_contract_7 : pqcResidualCorrectMass labels wrongGuess source {true} = (9/100 : ℝ) := by
  rw [pqc_residual_correct_mass_flat labels wrongGuess source {true} amp reference flat_accepted]
  norm_num [good_labels,amp,Complex.norm_mul]

/-- Original complete source consumer or boundary fixture for `source_contract_8`; original hypotheses are retained. -/
theorem source_contract_8 : pqcResidualAcceptedMass labels source {true} = (9/25 : ℝ) := by
  rw [pqc_residual_accepted_mass_flat labels source {true} amp reference flat_accepted 4 accepted_card]
  norm_num [amp,Complex.norm_mul]

/-- Original complete source consumer or boundary fixture for `source_contract_9`; original hypotheses are retained. -/
theorem source_contract_9 : pqcResidualGoodReadoutMass labels wrongGuess source {true} reference = (9/200 : ℝ) := by
  rw [pqc_residual_good_readout_formula labels wrongGuess source {true} amp reference flat_accepted]
  norm_num [good_labels,amp,Complex.norm_mul]

/-- Original complete source consumer or boundary fixture for `source_contract_10`; original hypotheses are retained. -/
theorem source_contract_10 : Normalized (pqcResidualFourierState labels wrongGuess source) :=
  pqc_residual_fourier_state_normalized labels wrongGuess source source_normalized

/-- Original complete source consumer or boundary fixture for `source_contract_11`; original hypotheses are retained. -/
theorem source_contract_11 : (81/5000 : ℝ) ≤
    pqcResidualAcceptedReadoutMass labels wrongGuess source {true} reference := by
  have h := pqc_residual_fourier_recall_lower labels wrongGuess source {true}
    amp reference source_normalized flat_accepted 4 accepted_card
  rw [pqc_residual_correct_mass_flat labels wrongGuess source {true} amp reference flat_accepted] at h
  norm_num [good_labels,amp,Complex.norm_mul] at h
  exact h

end QatlibTests.PQCResidualReadoutRegression
