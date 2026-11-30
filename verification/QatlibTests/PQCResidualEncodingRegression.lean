/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources.ResidualEncoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FourierRecovery.ModularFourier.FiniteHarmonic

/-! Strict literal contracts and a noninjective-label, wrong-inverse consumer.
The imaginary source amplitude survives; the bad residual is not erased. -/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.FourierRecovery.ModularFourier.PqcSources Matrix
open scoped BigOperators

namespace QatlibTests.PQCResidualEncodingRegression

/-- Original complete source consumer or boundary fixture for `source_contract_1`; original hypotheses are retained. -/
theorem source_contract_1 : ∀ {K L : Type} [AddGroup K] (f : K → L) (guess : L → K),
    Function.Injective (fun k => (f k,k-guess (f k))) := by
  exact @pqc_residual_encode_injective

/-- Original complete source consumer or boundary fixture for `source_contract_2`; original hypotheses are retained. -/
theorem source_contract_2 : ∀ {K L : Type} [AddGroup K]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (f : K → L) (guess : L → K),
    (pqcResidualFrame f guess)ᴴ * pqcResidualFrame f guess = 1 := by
  exact @pqc_residual_frame_isometry

/-- Original complete source consumer or boundary fixture for `source_contract_3`; original hypotheses are retained. -/
theorem source_contract_3 : ∀ {K L : Type} [AddGroup K]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (f : K → L) (guess : L → K) (ψ : QState K),
    Normalized ψ → Normalized (pqcResidualState f guess ψ) := by
  exact @pqc_residual_state_normalized

/-- Original complete source consumer or boundary fixture for `source_contract_4`; original hypotheses are retained. -/
theorem source_contract_4 : ∀ {K L : Type} [AddGroup K]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (f : K → L) (guess : L → K) (ψ : QState K),
    MarginalProbRight (pqcResidualState f guess ψ) {0} =
      ∑ l : L, if f (guess l) = l then BornProb ψ (guess l) else 0 := by
  exact @pqc_residual_zero_born_mass

def labels (k : ZMod 3) : Bool := decide (k=2)
def wrongGuess (_ : Bool) : ZMod 3 := 1
noncomputable def source (k : ZMod 3) : ℂ :=
  if k=0 then 3/5 else if k=1 then (4/5)*Complex.I else 0

/-- Original complete source consumer or boundary fixture for `source_contract_5`; original hypotheses are retained. -/
theorem source_contract_5 : ¬Function.Injective labels := by
  intro h
  have he : labels 0=labels 1 := by decide
  have hz := h he
  norm_num at hz

/-- Original complete source consumer or boundary fixture for `source_contract_6`; original hypotheses are retained. -/
theorem source_contract_6 : pqcResidualEncode labels wrongGuess 0 = (false,2) := by decide
/-- Original complete source consumer or boundary fixture for `source_contract_7`; original hypotheses are retained. -/
theorem source_contract_7 : pqcResidualEncode labels wrongGuess 1 = (false,0) := by decide
/-- Original complete source consumer or boundary fixture for `source_contract_8`; original hypotheses are retained. -/
theorem source_contract_8 : pqcResidualEncode labels wrongGuess 2 = (true,1) := by decide

/-- Original complete source consumer or boundary fixture for `source_normalized`; original hypotheses are retained. -/
theorem source_normalized : Normalized source := by
  rw [normalized_iff_inner_self]
  unfold Qatlib.Foundations.PureStateMath.Inner dotProduct
  rw [show (Finset.univ : Finset (ZMod 3)) = {0,1,2} from by decide]
  norm_num [source, map_ofNat, show (0 : ZMod 3) ≠ 1 from by decide,
    show (0 : ZMod 3) ≠ 2 from by decide,
    show (1 : ZMod 3) ≠ 2 from by decide,
    show (1 : ZMod 3) ≠ 0 from by decide,
    show (2 : ZMod 3) ≠ 0 from by decide,
    show (2 : ZMod 3) ≠ 1 from by decide]
  ring_nf
  norm_num [Complex.I_sq]

/-- Original complete source consumer or boundary fixture for `source_contract_9`; original hypotheses are retained. -/
theorem source_contract_9 : Normalized (pqcResidualState labels wrongGuess source) :=
  pqc_residual_state_normalized labels wrongGuess source source_normalized

/-- Original complete source consumer or boundary fixture for `source_contract_10`; original hypotheses are retained. -/
theorem source_contract_10 : pqcResidualState labels wrongGuess source (false,0) = (4/5:ℂ)*Complex.I := by
  rw [pqc_residual_state_apply_zero]
  norm_num [labels,wrongGuess,source, show (1 : ZMod 3) ≠ 2 from by decide]

/-- Original complete source consumer or boundary fixture for `source_contract_11`; original hypotheses are retained. -/
theorem source_contract_11 : pqcResidualState labels wrongGuess source (false,2) = (3/5:ℂ) := by
  have h := pqc_residual_state_apply_image labels wrongGuess source (0 : ZMod 3)
  norm_num [pqcResidualEncode,labels,wrongGuess,source] at h ⊢
  exact h

/-- Original complete source consumer or boundary fixture for `source_contract_12`; original hypotheses are retained. -/
theorem source_contract_12 : MarginalProbRight (pqcResidualState labels wrongGuess source) {0} = (16/25:ℝ) := by
  rw [pqc_residual_zero_born_mass]
  simp only [Fintype.sum_bool]
  norm_num [labels,wrongGuess,BornProb,source,Complex.norm_mul,
    show (1 : ZMod 3) ≠ 2 from by decide]

end QatlibTests.PQCResidualEncodingRegression
