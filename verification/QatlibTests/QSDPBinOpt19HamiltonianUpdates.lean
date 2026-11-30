/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSDPBinOpt19.MainResults.HamiltonianUpdates

/-! Checks the MaxQP separation and stopping theorems on two-dimensional density operators. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QSDPBinOpt19.MainResults (huIterationBound ncard)
open Qatlib.Papers.QSDPBinOpt19.MainResults
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

set_option autoImplicit false

namespace QatlibTests.QSDPBinOpt19HamiltonianUpdates

noncomputable section

/-- A Hermitian objective with both a positive and a negative eigenvalue. -/
private def objective : Operator 2 := Matrix.diagonal ![1, -1]

/-- The pure state with diagonal concentrated on the positive eigenspace. -/
private def concentrated : Operator 2 := Matrix.diagonal ![1, 0]

/-- The uniform density operator in dimension two. -/
private def uniform : Operator 2 := Matrix.diagonal ![1 / 2, 1 / 2]

/-- The test objective is Hermitian. -/
private theorem objective_hermitian : objective.IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num [IsSelfAdjoint]

/-- The test objective has spectral norm at most one. -/
private theorem objective_norm_le : ‖objective‖ ≤ 1 := by
  rw [objective, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> norm_num

/-- The uniform comparison matrix is a density operator. -/
private theorem uniform_density : IsDensityOperator uniform := by
  constructor
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  · norm_num [uniform, Matrix.trace, Fin.sum_univ_two]

/-- The signed objective is the difference of the two diagonal masses. -/
private theorem objective_pairing (ρ : Operator 2) :
    tracePairing objective ρ = (ρ 0 0).re - (ρ 1 1).re := by
  simp [tracePairing, objective, Matrix.trace, Fin.sum_univ_two, sub_eq_add_neg]

/-- The halfspace test separates the uniform state from the objective-one pure state. -/
example : (1 / 4 : ℝ) ≤
    tracePairing (-objective) uniform - tracePairing (-objective) concentrated := by
  have h := halfspace_oracle_spec objective uniform 1 (1 / 2) 0
    objective_hermitian objective_norm_le (by norm_num [objective_pairing, uniform])
  have hreject : halfspaceOracle objective 1 (1 / 2) 0 = some (-objective) := by
    norm_num [halfspaceOracle]
  rw [hreject] at h
  have hgap := h.2.2 concentrated (by norm_num [objective_pairing, concentrated])
  norm_num at hgap
  exact hgap

/-- A diagonal estimate with nonzero error still certifies a strictly positive gap
between the concentrated state and the uniform state. -/
example : (1 / 4 : ℝ) ≤ tracePairing objective concentrated - tracePairing objective uniform := by
  have h := diagonal_oracle_spec concentrated (1 / 2) ![15 / 16, 1 / 16] (by
    norm_num [concentrated, Fin.sum_univ_two])
  have hreject : diagonalOracle (1 / 2) (![(15 / 16 : ℝ), 1 / 16] : Fin 2 → ℝ) =
      some objective := by
    unfold diagonalOracle objective
    norm_num [ncard, Fin.sum_univ_two]
  rw [hreject] at h
  have hgap := h.2.2 uniform (by intro i; fin_cases i <;> norm_num [uniform, ncard])
  norm_num at hgap
  exact hgap

/-- The exact estimators for the two-dimensional MaxQP instance satisfy the oracle contract. -/
private theorem exact_oracle_spec (target : ℝ) :
    IsSeparationOracle
      (maxqpOracle objective target (1 / 2) (tracePairing objective) (fun ρ i => (ρ i i).re))
      (fun σ => target ≤ tracePairing objective σ ∧ ∀ i, (σ i i).re = (ncard (Fin 2))⁻¹)
      (fun ρ => target - 1 / 2 ≤ tracePairing objective ρ ∧ diagonalDeviation ρ ≤ 1 / 2)
      (1 / 2) :=
  maxqp_oracle_spec objective target (1 / 2) _ _ objective_hermitian objective_norm_le
    (by intros; norm_num) (by intros; norm_num)

/-- With target zero the bounded run accepts a density operator satisfying both tolerances. -/
example : ∃ t < huIterationBound 2 (1 / 2),
    let oracle :=
      maxqpOracle objective 0 (1 / 2) (tracePairing objective) (fun ρ i => (ρ i i).re)
    oracle (huIterate oracle (1 / 2) t) = none ∧
      IsDensityOperator (huIterate oracle (1 / 2) t) ∧
      -(1 / 2 : ℝ) ≤ tracePairing objective (huIterate oracle (1 / 2) t) ∧
      diagonalDeviation (huIterate oracle (1 / 2) t) ≤ 1 / 2 := by
  rcases hu_accepts_or_infeasible (by decide) (by norm_num) (by norm_num)
      (exact_oracle_spec 0) with h | h
  · simpa using h
  · exact (h ⟨uniform, uniform_density, by
      constructor
      · norm_num [objective_pairing, uniform]
      · intro i
        fin_cases i <;> norm_num [uniform, ncard]⟩).elim

/-- A fixed nonzero separator rejects every iterate when the objective target is two. -/
example : ¬ ∃ ρ : Operator 2, IsDensityOperator ρ ∧
    (2 : ℝ) ≤ tracePairing objective ρ := by
  let oracle : Operator 2 → Option (Operator 2) := fun _ => some (-objective)
  have hSpec : IsSeparationOracle oracle
      (fun σ => (2 : ℝ) ≤ tracePairing objective σ) (fun ρ => IsDensityOperator ρ) (1 / 2) := by
    intro ρ hρ
    refine ⟨objective_hermitian.neg, by simpa using objective_norm_le, ?_⟩
    intro σ hσ
    have ht := congrArg Complex.re hρ.2
    simp [Matrix.trace, Fin.sum_univ_two] at ht
    have hp : 0 ≤ (ρ 1 1).re := (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := 1))).1
    have hn (τ : Operator 2) : tracePairing (-objective) τ = -tracePairing objective τ := by
      simp only [tracePairing, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    rw [hn, hn]
    linarith [objective_pairing ρ]
  exact hu_timeout_infeasible (by decide) (by norm_num) (by norm_num) hSpec
    (by intro t ht; simp [oracle])

#print axioms halfspace_oracle_spec
#print axioms diagonal_oracle_spec
#print axioms maxqp_oracle_spec
#print axioms hu_timeout_infeasible
#print axioms hu_accepts_or_infeasible

end
end QatlibTests.QSDPBinOpt19HamiltonianUpdates
