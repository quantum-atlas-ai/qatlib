/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Qatlib.Papers.QRegression21.MainResults.LossEstimation.SourceLossEstimation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frank–Wolfe curvature of the empirical least-squares loss

Definition 3.1 and Theorem 3.2 of [ChenDeWolf2021QRegression] bound the
curvature from the first-order loss remainder. This module identifies that
remainder with the quadratic form of the sample Hessian. Only positive steps
enter the normalized remainder. Its limit at step zero is the same quadratic form.

<https://arxiv.org/pdf/2110.13086v2#page=12>
-/

namespace Qatlib.Papers.QRegression21.MainResults

open Qatlib.Papers.QRegression21.MainResults (l1Ball l1Norm)
open Qatlib.Papers.QRegression21.MainResults.LossEstimation
  (hessianForm lsLoss theorem_3_2_curvature)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {N d : ℕ}

/-- The directional derivative of the empirical least-squares loss. -/
def leastSquaresSlope (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (x v : Fin d → ℝ) : ℝ :=
  (2 / (N : ℝ)) * ∑ i, ((∑ j, X i j * x j) - y i) * (∑ j, X i j * v j)

/-- The loss on a line is the original loss plus its linear and quadratic terms. -/
theorem leastSquares_along_line (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (x v : Fin d → ℝ) (γ : ℝ) :
    lsLoss X y (fun j => x j + γ * v j) =
      lsLoss X y x + γ * leastSquaresSlope X y x v + γ ^ 2 * (hessianForm X v / 2) := by
  let a (i : Fin N) := (∑ j, X i j * x j) - y i
  let b (i : Fin N) := ∑ j, X i j * v j
  have hrow (i : Fin N) : (∑ j, X i j * (x j + γ * v j)) - y i = a i + γ * b i := by
    have hfactor : (∑ j, X i j * (γ * v j)) = γ * b i := by
      dsimp only [b]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, hfactor]
    dsimp only [a]
    ring
  have hpoly : (∑ i, (a i + γ * b i) ^ 2) =
      (∑ i, a i ^ 2) + 2 * γ * (∑ i, a i * b i) + γ ^ 2 * (∑ i, b i ^ 2) := by
    calc
      _ = ∑ i, (a i ^ 2 + 2 * γ * (a i * b i) + γ ^ 2 * b i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold lsLoss leastSquaresSlope hessianForm
  simp_rw [hrow, hpoly]
  change (1 / (N : ℝ)) * ((∑ i, a i ^ 2) + 2 * γ * (∑ i, a i * b i) +
      γ ^ 2 * (∑ i, b i ^ 2)) =
    (1 / (N : ℝ)) * (∑ i, a i ^ 2) + γ * ((2 / (N : ℝ)) * (∑ i, a i * b i)) +
      γ ^ 2 * (((2 / (N : ℝ)) * (∑ i, b i ^ 2)) / 2)
  ring

/-- The linear term is the derivative of the actual sample loss along the chosen line. -/
theorem hasDerivAt_leastSquares_line (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (x v : Fin d → ℝ) :
    HasDerivAt (fun t => lsLoss X y (fun j => x j + t * v j))
      (leastSquaresSlope X y x v) 0 := by
  have hconst : HasDerivAt (fun _ : ℝ => lsLoss X y x) 0 0 := hasDerivAt_const _ _
  have hlinear : HasDerivAt (fun t : ℝ => t * leastSquaresSlope X y x v)
      (leastSquaresSlope X y x v) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (leastSquaresSlope X y x v)
  have hquad : HasDerivAt (fun t : ℝ => t ^ 2 * (hessianForm X v / 2)) 0 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (hessianForm X v / 2))
  have hfun : (fun t => lsLoss X y (fun j => x j + t * v j)) =
      fun t => lsLoss X y x + t * leastSquaresSlope X y x v +
        t ^ 2 * (hessianForm X v / 2) := funext (leastSquares_along_line X y x v)
  rw [hfun]
  have h := (hconst.add hlinear).add hquad
  rw [zero_add, add_zero] at h
  exact h

/-- The normalized Frank–Wolfe remainder for the step from `x` towards `s`. -/
def leastSquaresRemainder (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (x s : Fin d → ℝ) (γ : ℝ) : ℝ :=
  let v := fun j => s j - x j
  (2 / γ ^ 2) * (lsLoss X y (fun j => x j + γ * v j) -
    lsLoss X y x - γ * leastSquaresSlope X y x v)

/-- The normalized remainder at a nonzero step is independent of the step size. -/
theorem leastSquares_remainder_eq_hessian (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (x s : Fin d → ℝ) (γ : ℝ) (hγ : γ ≠ 0) :
    leastSquaresRemainder X y x s γ = hessianForm X (fun j => s j - x j) := by
  dsimp only [leastSquaresRemainder]
  rw [leastSquares_along_line]
  field_simp [hγ]
  ring

/-- The empirical least-squares curvature on the unit ℓ1 ball. -/
def leastSquaresCurvature (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ) : ℝ :=
  sSup { c | ∃ (x s : Fin d → ℝ) (γ : ℝ), l1Ball x ∧ l1Ball s ∧
    0 < γ ∧ γ ≤ 1 ∧ c = leastSquaresRemainder X y x s γ }

/-- Bounded sample coordinates imply Frank–Wolfe curvature at most eight on
the unit ℓ1 ball, as in Theorem 3.2 of [ChenDeWolf2021QRegression]. -/
theorem leastSquaresCurvature_le_eight (X : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (hX : ∀ i j, |X i j| ≤ 1) : leastSquaresCurvature X y ≤ 8 := by
  unfold leastSquaresCurvature
  have hzero : l1Ball (fun _ : Fin d => 0) := by simp [l1Ball, l1Norm]
  refine csSup_le
    ⟨_, fun _ => 0, fun _ => 0, 1, hzero, hzero, zero_lt_one, le_rfl, rfl⟩ ?_
  rintro c ⟨x, s, γ, hx, hs, hγ, _, rfl⟩
  rw [leastSquares_remainder_eq_hessian X y x s γ hγ.ne']
  exact theorem_3_2_curvature X hX x s hx hs

end

end Qatlib.Papers.QRegression21.MainResults
