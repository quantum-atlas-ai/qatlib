/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Inconclusive effects in minimum-error discrimination

For a common success score, discard an inconclusive label by assigning its positive effect to
any chosen conclusive label. The exact change is its Born contribution for that preparation.
For the fixed three-dimensional example, a nonzero inconclusive effect can be optimal because
both preparations have support orthogonal to it.
-/

namespace Qatlib.Papers.ErrTolQsd26.MainResults

open Qatlib.Foundations.PureStateMath
open Matrix
open scoped BigOperators ComplexOrder

set_option autoImplicit false
set_option warningAsError true

variable {L : Type*} [Fintype L] {D : ℕ}

/-- A conclusive measurement has positive effects summing to the identity. -/
def Conclusive (E : L → Operator D) : Prop :=
  (∑ i, E i) = 1 ∧ ∀ i, (E i).PosSemidef

/-- An augmented measurement includes a positive effect for the inconclusive outcome. -/
def Augmented (E : L → Operator D) (R : Operator D) : Prop :=
  (∑ i, E i) + R = 1 ∧ (∀ i, (E i).PosSemidef) ∧ R.PosSemidef

/-- The source success score uses only the effects bearing the correct label. -/
noncomputable def success (ρ : L → Operator D) (prior : L → ℝ) (E : L → Operator D) : ℝ :=
  ∑ i, prior i * ((ρ i * E i).trace).re

/-- A positive inconclusive effect can be assigned to one conclusive label. -/
noncomputable def assignEffect (E : L → Operator D) (R : Operator D) (k : L) : L → Operator D := by
  classical
  exact fun i => E i + (if i = k then R else 0)

/-- Appending the zero inconclusive effect preserves feasibility. -/
theorem embed (E : L → Operator D) (hE : Conclusive E) : Augmented E 0 := by
  exact ⟨by simpa using hE.1, hE.2, Matrix.PosSemidef.zero⟩

/-- Assigning the inconclusive effect produces an actual conclusive measurement. -/
theorem assigned_conclusive (E : L → Operator D) (R : Operator D) (k : L)
    (hE : Augmented E R) : Conclusive (assignEffect E R k) := by
  classical
  refine ⟨?_, ?_⟩
  · simpa [assignEffect, Finset.sum_add_distrib] using hE.1
  · intro i
    by_cases h : i = k
    · simpa [assignEffect, h] using (hE.2.1 i).add hE.2.2
    · simpa [assignEffect, h] using hE.2.1 i

/-- The exact gain in the success score is the selected preparation's inconclusive mass. -/
theorem assigned_success (ρ : L → Operator D) (prior : L → ℝ)
    (E : L → Operator D) (R : Operator D) (k : L) :
    success ρ prior (assignEffect E R k) =
      success ρ prior E + prior k * ((ρ k * R).trace).re := by
  classical
  calc
    _ = ∑ i, (prior i * ((ρ i * E i).trace).re +
        if i = k then prior i * ((ρ i * R).trace).re else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = k <;>
        simp [assignEffect, h, Matrix.trace_add, Complex.add_re, mul_add]
    _ = _ := by simp [success, Finset.sum_add_distrib]

/-- Both measurement problems have exactly the same upper bounds on their success scores. -/
theorem same_success_upper_bounds (ρ : L → Operator D) (prior : L → ℝ)
    (hρ : ∀ i, IsDensityOperator (ρ i)) (hp : ∀ i, 0 ≤ prior i) (k : L) (bound : ℝ) :
    (∀ E : L → Operator D, Conclusive E → success ρ prior E ≤ bound) ↔
      (∀ (E : L → Operator D) (R : Operator D), Augmented E R → success ρ prior E ≤ bound) := by
  constructor
  · intro h E R hE
    have hg := h (assignEffect E R k) (assigned_conclusive E R k hE)
    rw [assigned_success] at hg
    have hn := Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion.trace_mul_nonneg
      (hρ k).1 hE.2.2
    have hgain := mul_nonneg (hp k) hn
    linarith
  · intro h E hE
    exact h E 0 (embed E hE)

/-- Every strictly positive prior preparation has zero inconclusive mass at any optimum. -/
theorem optimal_inconclusive_silent (ρ : L → Operator D) (prior : L → ℝ)
    (hρ : ∀ i, IsDensityOperator (ρ i)) (E : L → Operator D) (R : Operator D)
    (hE : Augmented E R)
    (optimal : ∀ (F : L → Operator D) (S : Operator D),
      Augmented F S → success ρ prior F ≤ success ρ prior E) (k : L) (hk : 0 < prior k) :
    ((ρ k * R).trace).re = 0 := by
  have h := optimal (assignEffect E R k) 0 (embed _ (assigned_conclusive E R k hE))
  rw [assigned_success] at h
  have hg : prior k * ((ρ k * R).trace).re ≤ 0 := by linarith
  exact le_antisymm (nonpos_of_mul_nonpos_right hg hk)
    (Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion.trace_mul_nonneg (hρ k).1 hE.2.2)

/-- The projection onto one of the three computational basis vectors. -/
noncomputable def basisProjection (i : Fin 3) : Operator 3 :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

/-- The first two basis projections serve as distinct states and correct-label effects. -/
noncomputable def preparations (k : Fin 2) : Operator 3 :=
  basisProjection (Fin.castLE (by decide : 2 ≤ 3) k)

/-- The unused third direction is a nonzero inconclusive effect. -/
noncomputable def unusedEffect : Operator 3 := basisProjection 2

/-- A diagonal basis projection is a positive, trace-one density operator. -/
theorem basis_projection_density (i : Fin 3) : IsDensityOperator (basisProjection i) := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro j
    by_cases h : j = i <;> simp [h]
  · simp [basisProjection, Matrix.trace_diagonal]

/-- Tracing a basis state against an effect extracts the corresponding diagonal entry. -/
theorem basis_born (i : Fin 3) (A : Operator 3) :
    (basisProjection i * A).trace = A i i := by
  simp [basisProjection, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, ite_mul]

/-- The two conclusive effects and the unused direction form a physical measurement. -/
theorem three_outcomes_feasible : Augmented preparations unusedEffect := by
  refine ⟨?_, fun i => (basis_projection_density _).1, (basis_projection_density _).1⟩
  rw [Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [preparations, unusedEffect, basisProjection, Matrix.one_apply]

/-- In the concrete orthogonal example there is no rejection on either input state. -/
theorem concrete_inconclusive_silent (k : Fin 2) : (preparations k * unusedEffect).trace = 0 := by
  unfold preparations
  rw [basis_born]
  fin_cases k <;> norm_num [unusedEffect, basisProjection]

/-- The unused direction is an actual nonzero operator. -/
theorem unused_effect_ne_zero : unusedEffect ≠ 0 := by
  intro h
  have hentry := congrArg (fun A : Operator 3 => A 2 2) h
  simp [unusedEffect, basisProjection] at hentry

/-- The two equally likely basis states are both identified with probability one. -/
theorem concrete_success : success preparations (fun _ => 1 / 2) preparations = 1 := by
  unfold success
  rw [Fin.sum_univ_two]
  norm_num [preparations, basis_born, basisProjection]

/-- The success of any augmented measurement for the two equally likely states is at most one. -/
theorem concrete_upper (E : Fin 2 → Operator 3) (R : Operator 3) (hE : Augmented E R) :
    success preparations (fun _ => 1 / 2) E ≤ 1 := by
  have hsum (i : Fin 3) : (E 0 i i).re + (E 1 i i).re + (R i i).re = 1 := by
    have h := congrArg (fun A : Operator 3 => (A i i).re) hE.1
    simpa [Fin.sum_univ_two, Matrix.add_apply, Complex.add_re] using h
  have hn (J : Operator 3) (hJ : J.PosSemidef) (i : Fin 3) : 0 ≤ (J i i).re :=
    (RCLike.nonneg_iff.mp (hJ.diag_nonneg (i := i))).1
  have h₀ : (E 0 0 0).re ≤ 1 := by
    linarith [hsum 0, hn (E 1) (hE.2.1 1) 0, hn R hE.2.2 0]
  have h₁ : (E 1 1 1).re ≤ 1 := by
    linarith [hsum 1, hn (E 0) (hE.2.1 0) 1, hn R hE.2.2 1]
  unfold success
  rw [Fin.sum_univ_two]
  simp only [preparations, basis_born]
  change (1 / 2 : ℝ) * (E 0 0 0).re + (1 / 2 : ℝ) * (E 1 1 1).re ≤ 1
  linarith

/-- A physical optimum of MED+ can retain a nonzero inconclusive effect. -/
theorem nonzero_inconclusive_optimum :
    Augmented preparations unusedEffect ∧ unusedEffect ≠ 0 ∧
      (∀ k, IsDensityOperator (preparations k)) ∧
      ∀ (E : Fin 2 → Operator 3) (R : Operator 3), Augmented E R →
        success preparations (fun _ => 1 / 2) E ≤
          success preparations (fun _ => 1 / 2) preparations := by
  refine ⟨three_outcomes_feasible, unused_effect_ne_zero, fun _ => basis_projection_density _, ?_⟩
  intro E R hE
  rw [concrete_success]
  exact concrete_upper E R hE

end Qatlib.Papers.ErrTolQsd26.MainResults
