/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal diagonal metric for a square-zero chain

A determinant calculation bounds the diagonal weights of any symmetric
positive metric satisfying the Lyapunov inequality on a real two-state chain.
A diagonal choice attains this bound and certifies both signs of the chain.
-/

public section

set_option autoImplicit false

namespace Qatlib.Concepts.DissipativeODE.DarkStability.SquareZero

open Matrix

/-- The slack matrix for a symmetric metric on the square-zero chain with upper entry
`2 * b`. Its positive semidefiniteness certifies the desired Lyapunov rate. -/
@[expose] def slack (b ε p q r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![p, q; q, r]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2 * b; 0, 0]
  (2 * ε) • P - Aᵀ * P - P * A

/-- The metric's off-diagonal entry can only make the determinant certificate weaker. -/
theorem det_slack (b ε p q r : ℝ) :
    (slack b ε p q r).det = 4 * (ε ^ 2 * (p * r - q ^ 2) - b ^ 2 * p ^ 2) := by
  simp [slack, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  ring

/-- Every symmetric positive metric satisfying the chain's Lyapunov inequality must
separate the two coordinate weights by the square of the inverse rate slack. -/
theorem optimal_metric_obstruction (b ε p q r : ℝ) (hp : 0 < p)
    (h : (slack b ε p q r).PosSemidef) : b ^ 2 * p ≤ ε ^ 2 * r := by
  have hd := h.det_nonneg
  rw [det_slack] at hd
  have hq : 0 ≤ ε ^ 2 * q ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm : p * (b ^ 2 * p) ≤ p * (ε ^ 2 * r) := by nlinarith
  exact (mul_le_mul_iff_of_pos_left hp).mp hm

/-- The diagonal metric with weights `ε²,b²` attains the determinant obstruction. The
same construction for `-b` certifies the opposite edge in this metric. -/
theorem metric_attains (b ε : ℝ) (hε : 0 ≤ ε) :
    (slack b ε (ε ^ 2) 0 (b ^ 2)).PosSemidef ∧
      (slack (-b) ε (ε ^ 2) 0 (b ^ 2)).PosSemidef := by
  have h (c : ℝ) :
      (slack c ε (ε ^ 2) 0 (c ^ 2)).PosSemidef := by
    let G : Matrix (Fin 1) (Fin 2) ℝ := !![ε, -c]
    have hgram : slack c ε (ε ^ 2) 0 (c ^ 2) = (2 * ε) • (Gᴴ * G) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slack, G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;>
        ring_nf <;> simp
    rw [hgram]
    exact (Matrix.posSemidef_conjTranspose_mul_self G).smul (mul_nonneg (by norm_num) hε)
  exact ⟨h b, by simpa only [neg_sq] using h (-b)⟩

end Qatlib.Concepts.DissipativeODE.DarkStability.SquareZero
