/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspOrbitRecord
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspSourceJointRow

@[expose] public section

/-!
# Composite law of the source Abelian stabilizer measurement

[Kitaev1995], Section 4. For one register prepared at the input
point of the orbit, the decoded character outcome has the uniform
mixture of the actual eigenstate conditional rows. The outcome
space includes a failure label distinct from every character.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The uniform conditional mixture, with an outcome reserved for a
record which does not decode to any character. -/
def aspSourceMeasuredLaw {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (ε : ℝ) : FinDist (Option (AddChar (AspSourceQuotient k a) ℂ)) where
  prob η := (Fintype.card (AspSourceQuotient k a) : ℝ)⁻¹ *
    ∑ χ : AddChar (AspSourceQuotient k a) ℂ, (aspSourceConditionalRow a n ε χ).prob η
  nonneg η := mul_nonneg (by positivity) (Finset.sum_nonneg
    (fun χ _ => (aspSourceConditionalRow a n ε χ).nonneg η))
  sum_one := by
    let E := AspSourceQuotient k a
    have hq : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change (∑ η : Option (AddChar E ℂ), (Fintype.card E : ℝ)⁻¹ *
      ∑ χ : AddChar E ℂ, (aspSourceConditionalRow a n ε χ).prob η) = 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [FinDist.sum_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      AddChar.card_eq, inv_mul_cancel₀ hq]

/-- Preparing the specific orbit input point and measuring successive
coordinate trials yields the uniform mixture of all character
eigenstate rows, for every decoded label including failure. -/
theorem asp_source_measured_law_born {k : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (n : ℕ) (hn : 0 < n) (ε : ℝ)
    (η : Option (AddChar (AspSourceQuotient k a) ℂ)) :
    let E := AspSourceQuotient k a
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    (aspSourceMeasuredLaw a n ε).prob η =
      ∑ ω ∈ Finset.univ.filter (fun ω => aspSourceReadoutCharacter a n ε ω = η),
        ∑ i : E, ‖aspOrbitRecordBranch a l s ω (Ket (0 : E)) i‖^2 := by
  let E := AspSourceQuotient k a
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let r := 2^(2*n)
  let h := permutation_phase_source_power_range n hn
  let records := Finset.univ.filter
    (fun ω : AspSourceJointRecord k n ε => aspSourceReadoutCharacter a n ε ω = η)
  change (Fintype.card E : ℝ)⁻¹ * (∑ χ : AddChar E ℂ,
    ∑ ω ∈ records, (aspSourceJointRecordLaw a n ε χ).prob ω) = _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [asp_orbit_record_mixture a l r s h ω]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  exact asp_source_joint_record_born a n hn ε χ ω

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
