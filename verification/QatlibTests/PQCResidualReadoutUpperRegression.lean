/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ResidualReadoutUpper
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic

/-! Literal upper-bound contract with genuine noninjective labels, a valid
selected preimage and zero fallbacks, rejection, and unequal complex phases. -/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources Matrix
open scoped BigOperators

namespace QatlibTests.PQCResidualReadoutUpperRegression

/-- Original complete source consumer or boundary fixture for `source_contract_1`; original hypotheses are retained. -/
theorem source_contract_1 : ∀ {K G C : Type} [AddGroup K] [Fintype K] [DecidableEq K]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype C] [DecidableEq C]
    (f : K → G × C) (guess : G × C → K) (ψ : QState K) (kept : Finset C)
    (amp : C → ℝ) (η : AddChar G ℂ) (ell : ℕ),
    (∀ k, (f k).2 ∈ kept → BornProb ψ k = (amp (f k).2)^2) →
    (∀ c ∈ kept, (Finset.univ.filter fun k => (f k).2 = c).card = ell) →
    (f 0).2 ∉ kept →
    (∀ y c, c ∈ kept → f (guess (y,c)) = (y,c) ∨ guess (y,c) = 0) →
    MeasureProb (pqcResidualFourierState f guess ψ) ({η} ×ˢ (kept ×ˢ Finset.univ)) ≤
      2*((ell : ℝ)/Fintype.card G *
          (∑ k, if (f k).2 ∈ kept ∧ guess (f k) = k then BornProb ψ k else 0) +
        ((∑ k, if (f k).2 ∈ kept then BornProb ψ k else 0) -
          (∑ k, if (f k).2 ∈ kept ∧ guess (f k) = k then BornProb ψ k else 0)) /
            Fintype.card G) := by
  exact @pqc_residual_fourier_valid_or_zero_upper

def labels (k : ZMod 5) : ZMod 3 × Fin 3 :=
  if k = 0 then (0,0) else
  if k = 1 ∨ k = 2 then (1,1) else
  if k = 3 then (0,2) else (2,2)

def guess (l : ZMod 3 × Fin 3) : ZMod 5 :=
  if l = (1,1) then 1 else 0

def kept : Finset (Fin 3) := {1,2}

noncomputable def source (k : ZMod 5) : ℂ :=
  if k = 0 then 4/5 else
  if k = 1 then (3/10)*Complex.I else
  if k = 2 then -(3/10) else
  if k = 3 then -(3/10)*Complex.I else 3/10

noncomputable def amp (_ : Fin 3) : ℝ := 3/10

noncomputable def character : AddChar (ZMod 3) ℂ :=
  AddChar.zmodAddEquiv (1 : ZMod 3)

/-- Original complete source consumer or boundary fixture for `source_born`; original hypotheses are retained. -/
theorem source_born (k : ZMod 5) :
    BornProb source k = if k=0 then (16/25 : ℝ) else 9/100 := by
  fin_cases k
  · change ‖(4/5 : ℂ)‖^2 = (16/25 : ℝ)
    norm_num
  · change ‖(3/10 : ℂ)*Complex.I‖^2 = (9/100 : ℝ)
    norm_num [norm_mul]
  · change ‖-(3/10 : ℂ)‖^2 = (9/100 : ℝ)
    norm_num
  · change ‖-(3/10 : ℂ)*Complex.I‖^2 = (9/100 : ℝ)
    norm_num [norm_mul]
  · change ‖(3/10 : ℂ)‖^2 = (9/100 : ℝ)
    norm_num

/-- Original complete source consumer or boundary fixture for `source_normalized`; original hypotheses are retained. -/
theorem source_normalized : Normalized source := by
  unfold Normalized
  change (∑ k : ZMod 5, BornProb source k) = 1
  simp_rw [source_born]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul]
  norm_num [show (Finset.univ.filter fun k : ZMod 5 => k=0).card=1 from by decide,
    show (Finset.univ.filter fun k : ZMod 5 => ¬k=0).card=4 from by decide]

/-- Original complete source consumer or boundary fixture for `flat`; original hypotheses are retained. -/
theorem flat : ∀ k, (labels k).2 ∈ kept →
    BornProb source k = (amp (labels k).2)^2 := by
  intro k hk
  have hk0 : k ≠ 0 := by
    intro h
    subst k
    exact (by decide : (labels (0 : ZMod 5)).2 ∉ kept) hk
  norm_num [source_born,hk0,amp]

/-- Original complete source consumer or boundary fixture for `zero_rejected`; original hypotheses are retained. -/
theorem zero_rejected : (labels 0).2 ∉ kept := by decide

/-- Original complete source consumer or boundary fixture for `full_card`; original hypotheses are retained. -/
theorem full_card : ∀ c ∈ kept,
    (Finset.univ.filter fun k : ZMod 5 => (labels k).2 = c).card = 2 := by
  intro c hc
  have hc12 : c=1 ∨ c=2 := by simpa [kept] using hc
  rcases hc12 with rfl | rfl <;> decide

/-- Original complete source consumer or boundary fixture for `valid_or_zero`; original hypotheses are retained. -/
theorem valid_or_zero : ∀ y c, c ∈ kept →
    labels (guess (y,c)) = (y,c) ∨ guess (y,c) = 0 := by
  intro y c _
  by_cases h : (y,c) = (1,1)
  · left
    rw [h]
    decide
  · right
    simp [guess,h]

/-- Original complete source consumer or boundary fixture for `source_contract_2`; original hypotheses are retained. -/
theorem source_contract_2 : ¬Function.Injective labels := by
  intro h
  have he : labels 1 = labels 2 := by decide
  exact (by decide : (1 : ZMod 5) ≠ 2) (h he)

/-- Original complete source consumer or boundary fixture for `source_contract_3`; original hypotheses are retained. -/
theorem source_contract_3 : source 1 ≠ source 2 := by
  change (3/10 : ℂ)*Complex.I ≠ -(3/10 : ℂ)
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- Original complete source consumer or boundary fixture for `correct_mass`; original hypotheses are retained. -/
theorem correct_mass : pqcResidualCorrectMass labels guess source kept = (9/100 : ℝ) := by
  unfold pqcResidualCorrectMass
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun k : ZMod 5 =>
      (labels k).2 ∈ kept ∧ guess (labels k) = k) = {1} := by decide
  rw [hf,Finset.sum_singleton,source_born]
  exact ite_eq_right (by decide)

/-- Original complete source consumer or boundary fixture for `accepted_mass`; original hypotheses are retained. -/
theorem accepted_mass : pqcResidualAcceptedMass labels source kept = (9/25 : ℝ) := by
  unfold pqcResidualAcceptedMass
  rw [← Finset.sum_filter]
  calc
    _ = ∑ k ∈ Finset.univ.filter (fun k : ZMod 5 => (labels k).2 ∈ kept), (9/100 : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := flat k (Finset.mem_filter.mp hk).2
      norm_num [amp] at h
      exact h
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      norm_num [show (Finset.univ.filter fun k : ZMod 5 => (labels k).2 ∈ kept).card=4 from by decide]

/-- Original complete source consumer or boundary fixture for `source_contract_4`; original hypotheses are retained. -/
theorem source_contract_4 : pqcResidualAcceptedReadoutMass labels guess source kept character ≤ (3/10 : ℝ) := by
  have h := pqc_residual_fourier_valid_or_zero_upper labels guess source kept amp character 2
    flat full_card zero_rejected valid_or_zero
  rw [correct_mass,accepted_mass] at h
  norm_num at h
  exact h

/-- Original complete source consumer or boundary fixture for `source_contract_5`; original hypotheses are retained. -/
theorem source_contract_5 : pqcResidualAcceptedReadoutMass labels (fun _ => 0) source kept character ≤
    (6/25 : ℝ) := by
  have hv : ∀ y c, c ∈ kept →
      labels ((fun _ : ZMod 3 × Fin 3 => (0 : ZMod 5)) (y,c)) = (y,c) ∨
        (fun _ : ZMod 3 × Fin 3 => (0 : ZMod 5)) (y,c) = 0 := by
    intro y c _
    exact Or.inr rfl
  have ha : pqcResidualCorrectMass labels (fun _ => 0) source kept = 0 := by
    unfold pqcResidualCorrectMass
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : (labels k).2 ∈ kept
    · have hn : (0 : ZMod 5) ≠ k := by
        intro h
        subst k
        exact zero_rejected hk
      simp [hk,hn]
    · simp [hk]
  have h := pqc_residual_fourier_valid_or_zero_upper labels (fun _ => 0) source kept
    amp character 2 flat full_card zero_rejected hv
  rw [ha,accepted_mass] at h
  norm_num at h
  exact h

/-- Original complete source consumer or boundary fixture for `source_contract_6`; original hypotheses are retained. -/
theorem source_contract_6 : pqcResidualAcceptedReadoutMass labels guess source ∅ character ≤ 0 := by
  have h := pqc_residual_fourier_valid_or_zero_upper labels guess source ∅ amp character 2
    (by simp) (by simp) (by simp) (by simp)
  simpa [pqcResidualCorrectMass,pqcResidualAcceptedMass] using h

end QatlibTests.PQCResidualReadoutUpperRegression
