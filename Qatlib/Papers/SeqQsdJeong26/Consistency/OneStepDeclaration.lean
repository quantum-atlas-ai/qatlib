/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.MeasurementStatisticsDefs
public import Qatlib.Papers.SeqQsdJeong26.Approximation.ActionPosterior
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Success after one measurement and a declaration

Proposition 3.1 of Jeong, Ji, Jang, and Jeong identifies the expected largest
posterior with the sum of largest joint masses. The formula includes impossible
outcomes, whose posterior may be totalized to zero because their contribution
vanishes. Independent optimal guesses at the outcomes attain this value.

<https://arxiv.org/html/2604.15393v1#S3.Thmtheorem1>
-/

namespace Qatlib.Papers.SeqQsdJeong26.Consistency

open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
  (FinitePOVM povmBorn_nonneg povmBorn_sum_one)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open Qatlib.Papers.SeqQsdJeong26.Approximation (observationMass observationPosterior)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {I O : Type} [Fintype I] [Nonempty I]

/-- The largest score among the finitely many hypotheses. -/
def greatestHypothesisScore (q : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty q

/-- Multiplying the optimal posterior score by the observation mass recovers
the largest joint mass, including when the observation is impossible. -/
theorem observationMass_mul_greatestPosterior (b likelihood : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hL : ∀ i, 0 ≤ likelihood i) :
    observationMass b likelihood * greatestHypothesisScore (observationPosterior b likelihood) =
      greatestHypothesisScore (fun i => b i * likelihood i) := by
  have hnonnegative (i : I) : 0 ≤ b i * likelihood i := mul_nonneg (hb i) (hL i)
  have hmass : 0 ≤ observationMass b likelihood :=
    Finset.sum_nonneg fun i _ => hnonnegative i
  have hpoint (i : I) : observationMass b likelihood * observationPosterior b likelihood i =
      b i * likelihood i := by
    by_cases hzero : observationMass b likelihood = 0
    · have hi : b i * likelihood i ≤ observationMass b likelihood :=
        Finset.single_le_sum (fun j _ => hnonnegative j) (Finset.mem_univ i)
      rw [hzero, zero_mul]
      exact (le_antisymm (hi.trans_eq hzero) (hnonnegative i)).symm
    · unfold observationPosterior
      field_simp [hzero]
  unfold greatestHypothesisScore
  rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
    (fun x : ℝ => observationMass b likelihood * x)
    (fun x y => mul_max_of_nonneg x y hmass)]
  congr 1
  funext i
  exact hpoint i

variable [Fintype O]

/-- The expected reward of declaring a maximizer of the posterior after one observation. -/
def oneStepPosteriorSuccess (b : I → ℝ) (likelihood : O → I → ℝ) : ℝ :=
  ∑ o, observationMass b (likelihood o) *
    greatestHypothesisScore (observationPosterior b (likelihood o))

/-- Proposition 3.1 on a finite prior and likelihood experiment. -/
theorem one_step_success_eq_joint_max (b : I → ℝ) (likelihood : O → I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hL : ∀ o i, 0 ≤ likelihood o i) :
    oneStepPosteriorSuccess b likelihood =
      ∑ o, greatestHypothesisScore (fun i => b i * likelihood o i) := by
  unfold oneStepPosteriorSuccess
  apply Finset.sum_congr rfl
  intro o _
  exact observationMass_mul_greatestPosterior b (likelihood o) hb (hL o)

/-- The value of the optimal posterior declaration is attained by a classical
guess rule on the observed outcomes, as in display (21). -/
theorem one_step_best_declaration (b : I → ℝ) (likelihood : O → I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hL : ∀ o i, 0 ≤ likelihood o i) :
    (∃ g : O → I, (∑ o, b (g o) * likelihood o (g o)) =
      oneStepPosteriorSuccess b likelihood) ∧
    (∀ g : O → I, (∑ o, b (g o) * likelihood o (g o)) ≤
      oneStepPosteriorSuccess b likelihood) := by
  rw [one_step_success_eq_joint_max b likelihood hb hL]
  constructor
  · have hw (o : O) : ∃ i, greatestHypothesisScore (fun i => b i * likelihood o i) =
        b i * likelihood o i := by
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : I => b i * likelihood o i)
      exact ⟨i, hi⟩
    choose g hg using hw
    exact ⟨g, Finset.sum_congr rfl fun o _ => (hg o).symm⟩
  · intro g
    exact Finset.sum_le_sum fun o _ =>
      Finset.le_sup' (fun i => b i * likelihood o i) (Finset.mem_univ (g o))

/-- For an actual finite POVM and genuine density operators, the observation
law is normalized and the one-measurement success equals the Born joint-mass formula. -/
theorem one_step_povm_success {D : ℕ} (E : FinitePOVM O D) (ρ : I → Operator D)
    (hρ : ∀ i, IsDensityOperator (ρ i)) (b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hnorm : ∑ i, b i = 1) :
    let likelihood (o : O) (i : I) := (Matrix.trace (E.effect o * ρ i)).re
    (∑ o, observationMass b (likelihood o)) = 1 ∧
      oneStepPosteriorSuccess b likelihood =
        ∑ o, greatestHypothesisScore (fun i => b i * likelihood o i) := by
  let likelihood (o : O) (i : I) := (Matrix.trace (E.effect o * ρ i)).re
  change (∑ o, observationMass b (likelihood o)) = 1 ∧
    oneStepPosteriorSuccess b likelihood =
      ∑ o, greatestHypothesisScore (fun i => b i * likelihood o i)
  refine ⟨?_, one_step_success_eq_joint_max b likelihood hb
    (fun o i => povmBorn_nonneg E (ρ i) (hρ i) o)⟩
  calc
    (∑ o, observationMass b (likelihood o)) = ∑ i, b i * ∑ o, likelihood o i := by
      simp only [observationMass, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ i, b i := by
      exact Finset.sum_congr rfl fun i _ => by
        rw [show (∑ o, likelihood o i) = 1 from povmBorn_sum_one E (ρ i) (hρ i), mul_one]
    _ = 1 := hnorm

end

end Qatlib.Papers.SeqQsdJeong26.Consistency
