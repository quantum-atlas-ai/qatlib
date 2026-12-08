/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-!
# Norm estimates for finite local sums

Commuting local maps give a two-site norm bound controlled by squared total
weight. A second inequality bounds the norm of a finite shell sum by a
geometric series when the individual shell bounds decay with ratio below one.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Concepts.LocalSumBounds

/-- Commuting site complements charge a pair to the smaller of its two
single-site bounds. Summing the resulting geometric means charges the
total to the square of the sum of the localization weights. -/
theorem localized_pair_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Type*} (p : V → E →ₗ[ℂ] E) (s : Finset V) (w : V → ℝ) (R : E) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ v ∈ s, 0 ≤ w v)
    (hcomm : ∀ u v W, p v (p u W) = p u (p v W))
    (hbound : ∀ v W, ‖p v W‖ ≤ 2 * ‖W‖)
    (hsite : ∀ v ∈ s, ‖p v R‖ ≤ C * (w v) ^ 2) :
    (∑ u ∈ s, ∑ v ∈ s, ‖p v (p u R)‖) ≤ (2 * C) * (∑ v ∈ s, w v) ^ 2 := by
  have hleft (u v : V) (hu : u ∈ s) : ‖p v (p u R)‖ ≤ (2 * C) * (w u) ^ 2 := by
    calc
      _ ≤ 2 * ‖p u R‖ := hbound v (p u R)
      _ ≤ 2 * (C * (w u) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsite u hu) (by norm_num)
      _ = _ := by ring
  have hpoint (u v : V) (hu : u ∈ s) (hv : v ∈ s) :
      ‖p v (p u R)‖ ≤ (2 * C) * (w u * w v) := by
    have hnonneg : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC
    rcases le_total (w u) (w v) with h | h
    · exact (hleft u v hu).trans (mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left h (hw u hu)) hnonneg)
    · rw [hcomm u v R]
      exact (hleft v u hv).trans (mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_right h (hw v hv)) hnonneg)
  calc
    _ ≤ ∑ u ∈ s, ∑ v ∈ s, (2 * C) * (w u * w v) :=
      Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpoint u v hu hv
    _ = ∑ u ∈ s, ((2 * C) * w u) * (∑ v ∈ s, w v) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => (mul_assoc _ _ _).symm
    _ = ((2 * C) * (∑ u ∈ s, w u)) * (∑ v ∈ s, w v) := by
      rw [Finset.mul_sum s w (2 * C), Finset.sum_mul]
    _ = _ := by ring

/-- A finite collection of spatial shell terms with geometric norm
decay is bounded by the infinite geometric budget, independently of
the total number of shells. -/
theorem geometric_shell_norm_sum_le {E : Type*} [NormedAddCommGroup E]
    (s : Finset ℕ) (shell : ℕ → E) (A q : ℝ)
    (hA : 0 ≤ A) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hshell : ∀ j ∈ s, ‖shell j‖ ≤ A * q ^ j) :
    ‖∑ j ∈ s, shell j‖ ≤ A * (1 - q)⁻¹ := by
  calc
    _ ≤ ∑ j ∈ s, ‖shell j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, A * q ^ j := Finset.sum_le_sum hshell
    _ = A * (∑ j ∈ s, q ^ j) := by rw [Finset.mul_sum]
    _ ≤ A * (∑' j : ℕ, q ^ j) := mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum s
        (fun j _ => pow_nonneg hq₀ j)) hA
    _ = _ := by rw [tsum_geometric_of_lt_one hq₀ hq₁]

end Qatlib.Concepts.LocalSumBounds
