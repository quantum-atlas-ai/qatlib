/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Objective values and overlaps for the orthonormal hard family

[GargEtAl2020NoSpeedup], Definition 11 and Lemma 13, in
[arXiv:2010.01801v1](https://arxiv.org/abs/2010.01801v1).
The normalized negative sum of the hard directions gives a low-value
witness. Every nearly optimal point must have negative overlap with each
direction. The estimates use the paper's parameter relation between the
dimension of the family, the error threshold and the norm penalty.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Qatlib.Papers.GradNoSpeedup20

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The number multiplying the norm penalty in the one-based term `i + 1`. -/
def penaltyIndex {k : ℕ} (i : Fin (k + 1)) : ℝ := (k : ℝ) - (i : ℕ)

/-- The maximum of the orthonormal linear scores with their indexed
norm penalties. -/
def hardObjective {k : ℕ} (v : Fin (k + 1) → E) (γ : ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    ⟪v i, x⟫_ℝ + penaltyIndex i * γ * ‖x‖

/-- Each overlap is bounded above by the objective when the common
penalty scale is nonnegative. -/
theorem inner_le_hard_objective {k : ℕ} (v : Fin (k + 1) → E) {γ : ℝ}
    (hγ : 0 ≤ γ) (x : E) (i : Fin (k + 1)) :
    ⟪v i, x⟫_ℝ ≤ hardObjective v γ x := by
  have hi : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
  have hp : 0 ≤ penaltyIndex i := sub_nonneg.mpr (by exact_mod_cast hi)
  calc
    _ ≤ ⟪v i, x⟫_ℝ + penaltyIndex i * γ * ‖x‖ :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg hp hγ) (norm_nonneg x))
    _ ≤ _ := by
      unfold hardObjective
      exact Finset.le_sup' (fun j => ⟪v j, x⟫_ℝ + penaltyIndex j * γ * ‖x‖)
        (Finset.mem_univ i)

/-- The negative sum of the orthonormal directions, scaled to unit norm,
is a feasible point whose objective value is at most `-9ε`. Here
`10ε√(k+1)=1` and `(k+1)γ≤ε`. -/
theorem exists_unit_witness_objective_le {k : ℕ} (v : Fin (k + 1) → E)
    (hv : Orthonormal ℝ v) {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hscale : 10 * ε * Real.sqrt ((k : ℝ) + 1) = 1)
    (hpenalty : ((k : ℝ) + 1) * γ ≤ ε) :
    ∃ y : E, ‖y‖ = 1 ∧ hardObjective v γ y ≤ -9 * ε := by
  let u := ∑ i, v i
  have hInner (i : Fin (k + 1)) : ⟪v i, u⟫_ℝ = 1 := by
    simpa [u] using hv.inner_right_fintype (fun _ => (1 : ℝ)) i
  have hNorm : ‖u‖ = Real.sqrt ((k : ℝ) + 1) := by
    rw [norm_eq_sqrt_real_inner, show ⟪u, u⟫_ℝ = (k : ℝ) + 1 by
      change ⟪∑ i, v i, u⟫_ℝ = _
      simp [sum_inner, hInner, Nat.cast_add]]
  let y := (-(10 * ε)) • u
  have hY : ‖y‖ = 1 := by
    rw [show y = (-(10 * ε)) • u from rfl, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hε), hNorm, hscale]
  refine ⟨y, hY, Finset.sup'_le _ _ ?_⟩
  intro i _
  have hYInner : ⟪v i, y⟫_ℝ = -(10 * ε) := by
    simp [y, real_inner_smul_right, hInner]
  rw [hYInner, hY, mul_one]
  have hindex : penaltyIndex i ≤ (k : ℝ) + 1 := by
    unfold penaltyIndex
    linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  linarith [mul_le_mul_of_nonneg_right hindex hγ]

/-- Lemma 13: any minimizer on the unit ball has value at most `-9ε`, and
an `ε`-approximate point has overlap at most `-8ε` with each direction.
The minimizer is supplied with its unit-ball optimality property. -/
theorem minimum_and_approximate_overlap {k : ℕ} (v : Fin (k + 1) → E)
    (hv : Orthonormal ℝ v) {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hscale : 10 * ε * Real.sqrt ((k : ℝ) + 1) = 1)
    (hpenalty : ((k : ℝ) + 1) * γ ≤ ε)
    (xstar : E) (hmin : ∀ y : E, ‖y‖ ≤ 1 → hardObjective v γ xstar ≤ hardObjective v γ y) :
    hardObjective v γ xstar ≤ -9 * ε ∧
      ∀ x : E, |hardObjective v γ x - hardObjective v γ xstar| ≤ ε →
        ∀ i : Fin (k + 1), ⟪v i, x⟫_ℝ ≤ -8 * ε := by
  obtain ⟨y, hy, hvalue⟩ := exists_unit_witness_objective_le v hv hε hγ hscale hpenalty
  have hstar := (hmin y hy.le).trans hvalue
  refine ⟨hstar, fun x hx i => ?_⟩
  have hx' := (le_abs_self _).trans hx
  have hi := inner_le_hard_objective v hγ x i
  linarith

/-- On a proper real inner-product space, the unit ball is compact and the
hard objective attains its minimum there. This includes the finite-dimensional
Euclidean setting of Lemma 13. -/
theorem exists_minimum_and_approximate_overlap [ProperSpace E] {k : ℕ} (v : Fin (k + 1) → E)
    (hv : Orthonormal ℝ v) {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hscale : 10 * ε * Real.sqrt ((k : ℝ) + 1) = 1)
    (hpenalty : ((k : ℝ) + 1) * γ ≤ ε) :
    ∃ xstar : E, ‖xstar‖ ≤ 1 ∧
      (∀ y : E, ‖y‖ ≤ 1 → hardObjective v γ xstar ≤ hardObjective v γ y) ∧
      hardObjective v γ xstar ≤ -9 * ε ∧
      ∀ x : E, |hardObjective v γ x - hardObjective v γ xstar| ≤ ε →
        ∀ i : Fin (k + 1), ⟪v i, x⟫_ℝ ≤ -8 * ε := by
  have hContinuous : Continuous (hardObjective v γ) := by
    unfold hardObjective
    apply Continuous.finset_sup'_apply
    intro i _
    exact (continuous_const.inner continuous_id).add (continuous_const.mul continuous_norm)
  have hNonempty : (Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩
  obtain ⟨xstar, hx, hmin⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_isMinOn hNonempty hContinuous.continuousOn
  have hmin' (y : E) (hy : ‖y‖ ≤ 1) : hardObjective v γ xstar ≤ hardObjective v γ y :=
    hmin (mem_closedBall_zero_iff.mpr hy)
  exact ⟨xstar, mem_closedBall_zero_iff.mp hx, hmin',
    minimum_and_approximate_overlap v hv hε hγ hscale hpenalty xstar hmin'⟩

end Qatlib.Papers.GradNoSpeedup20
