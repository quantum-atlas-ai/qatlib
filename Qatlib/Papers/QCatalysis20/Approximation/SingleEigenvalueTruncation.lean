/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Error from removing one eigenvalue of a squared factor

Equations (24)–(25) of [Quantum computing enhanced computational catalysis](https://arxiv.org/abs/2007.14460v2)
bound the change of a double-factorized Hamiltonian when dropping one term from one factor.
The norm argument uses contractivity of the spin-averaged operator for each term. The
operator product need not commute.
-/

open Finset
open scoped BigOperators

namespace Qatlib.Papers.QCatalysis20.Approximation

variable {A ι : Type*} [NormedRing A] [NormedAlgebra ℝ A] [Fintype ι] [DecidableEq ι]

/-- Averaging two operators of norm at most one gives an operator of norm at most one. -/
theorem norm_spin_average_le_one (O₀ O₁ : A) (h₀ : ‖O₀‖ ≤ 1) (h₁ : ‖O₁‖ ≤ 1) :
    ‖(1 / 2 : ℝ) • (O₀ + O₁)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  linarith only [norm_add_le O₀ O₁, h₀, h₁]

/-- Removing an eigencomponent from a squared factor incurs at most its magnitude times the
retained coefficient mass, plus half the square of the removed coefficient. -/
theorem single_eigenvalue_truncation_bound (coeff : ι → ℝ) (op : ι → A)
    (hop : ∀ i, ‖op i‖ ≤ 1) (k : ι) :
    ‖(1 / 2 : ℝ) • ((∑ i, coeff i • op i) ^ 2 - (∑ i ∈ univ.erase k, coeff i • op i) ^ 2)‖ ≤
      |coeff k| * (∑ i ∈ univ.erase k, |coeff i|) + (coeff k) ^ 2 / 2 := by
  let R : A := ∑ i ∈ univ.erase k, coeff i • op i
  let B : A := coeff k • op k
  let mass : ℝ := ∑ i ∈ univ.erase k, |coeff i|
  have hR : ‖R‖ ≤ mass := by
    apply (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hop i)
  have hB : ‖B‖ ≤ |coeff k| := by
    dsimp only [B]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hop k)
  have hfull : (∑ i, coeff i • op i) = R + B := sum_erase_add _ _ (mem_univ k) |>.symm
  rw [hfull]
  change ‖(1 / 2 : ℝ) • ((R + B) ^ 2 - R ^ 2)‖ ≤ |coeff k| * mass + (coeff k) ^ 2 / 2
  have hidentity : (R + B) ^ 2 - R ^ 2 = R * B + B * R + B * B := by noncomm_ring
  rw [hidentity, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have hRB := (norm_mul_le R B).trans
    (mul_le_mul hR hB (norm_nonneg B) ((norm_nonneg R).trans hR))
  have hBR := (norm_mul_le B R).trans (mul_le_mul hB hR (norm_nonneg R) (abs_nonneg _))
  have hBB := (norm_mul_le B B).trans (mul_le_mul hB hB (norm_nonneg B) (abs_nonneg _))
  have hsum := (norm_add_le (R * B + B * R) (B * B)).trans
    (add_le_add (norm_add_le (R * B) (B * R)) le_rfl)
  rw [mul_comm mass |coeff k|] at hRB
  nlinarith only [hsum, hRB, hBR, hBB, sq_abs (coeff k)]

end Qatlib.Papers.QCatalysis20.Approximation
