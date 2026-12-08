/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversaryHam11.MainResults.TerminalOverlap

/-!
# Weighted terminal overlap for a Hamiltonian adversary

The projective output condition in [YongeMallo2011], §3,
bounds the terminal progress of a nonnegative adversary weighted by a nonnegative principal
vector. The signed version requires a different endpoint argument.
-/

public section

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath Qatlib.Papers.AdversaryHam11.MainResults
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.AdversaryHam11.MainResults

/-- A successful binary measurement bounds the full nonnegative adversary progress by
the Ambainis overlap factor times the spectral norm of the adversary matrix. -/
theorem terminal_progress_le {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    {n : ℕ} (M : HamiltonianModel X H n) (f : X → Bool) {ε T : ℝ}
    (halg : BoundedErrorComputes M f ε T) (hε : ε ≤ 1 / 2)
    {Γ : Matrix X X ℝ} {δ : X → ℝ}
    (hΓ : ∀ x y, 0 ≤ Γ x y) (hsupp : ∀ x y, f x = f y → Γ x y = 0)
    (hδ : ∀ x, 0 ≤ δ x) (hunit : ∑ x, δ x ^ 2 = 1)
    (heig : Γ.mulVec δ = ‖Γ‖ • δ) :
    ‖progressMeasure Γ δ M.state T‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) * ‖Γ‖ := by
  let a := 2 * Real.sqrt (ε * (1 - ε))
  have hmass : (∑ x, ∑ y, Γ x y * δ x * δ y) = ‖Γ‖ := by
    calc
      _ = ∑ x, δ x * (Γ.mulVec δ) x := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = ‖Γ‖ * ∑ x, δ x ^ 2 := by
        rw [heig, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [hunit, mul_one]
  unfold progressMeasure
  calc
    _ ≤ ∑ x, ∑ y, ‖(Γ x y : ℂ) * (δ x : ℂ) * (δ y : ℂ) *
        Inner (M.state x T) (M.state y T)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ ∑ x, ∑ y, (Γ x y * δ x * δ y) * a := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases h : f x = f y
      · simp [hsupp x y h]
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hΓ x y),
          abs_of_nonneg (hδ x), abs_of_nonneg (hδ y)]
        exact mul_le_mul_of_nonneg_left (terminal_pair_overlap M f halg hε h)
          (mul_nonneg (mul_nonneg (hΓ x y) (hδ x)) (hδ y))
    _ = _ := by simp only [← Finset.sum_mul, hmass]; exact mul_comm _ _

end Qatlib.Papers.AdversaryHam11.MainResults
