/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excited-state mass after repeated overlap filtering

[GeTuraCirac2019], [fixed preprint](https://arxiv.org/pdf/1712.03193v2),
Appendix C, Eqs. (C10)–(C14). Multiplying each spectral component by its
overlap `η` times yields the squared weights `‖ψᵢ‖² ‖overlapᵢ‖^(2η)`.
The initial ground amplitude and the ground retention bound give a positive
lower bound on the total mass. The excited-state overlap bound is an input.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.GroundStPrep17

variable {I : Type*}

/-- The unnormalized mass of one label after repeated overlap filtering. -/
noncomputable def overlapFilterWeight (ψ overlap : I → ℂ) (η : ℕ) (i : I) : ℝ :=
  ‖ψ i‖ ^ 2 * ‖overlap i‖ ^ (2 * η)

/-- The squared norm of the filtered coefficient gives its weight in Eq. (C13). -/
theorem overlapFilterWeight_eq_norm_sq (ψ overlap : I → ℂ) (η : ℕ) (i : I) :
    overlapFilterWeight ψ overlap η i = ‖ψ i * overlap i ^ η‖ ^ 2 := by
  rw [overlapFilterWeight, norm_mul, mul_pow, norm_pow, ← pow_mul, Nat.mul_comm η 2]

variable [Fintype I] [DecidableEq I]

/-- The retained mass is positive and the excited fraction obeys the bound in Eq. (C14). -/
theorem repeated_overlap_excited_fraction (ψ overlap : I → ℂ) (η : ℕ) (g : I) (r : ℝ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hg : 0 < ‖ψ g‖)
    (hkeep : (1 / 2 : ℝ) ≤ ‖overlap g‖ ^ η)
    (hleak : ∀ i, i ≠ g → ‖overlap i‖ ≤ r) :
    ‖ψ g‖ ^ 2 / 4 ≤ ∑ i, overlapFilterWeight ψ overlap η i ∧
    (∑ i ∈ Finset.univ.erase g, overlapFilterWeight ψ overlap η i) /
      (∑ i, overlapFilterWeight ψ overlap η i) ≤ 4 * r ^ (2 * η) / ‖ψ g‖ ^ 2 := by
  have hweight (i : I) : 0 ≤ overlapFilterWeight ψ overlap η i := by
    unfold overlapFilterWeight
    positivity
  have hGround : ‖ψ g‖ ^ 2 / 4 ≤ ∑ i, overlapFilterWeight ψ overlap η i := by
    calc
      ‖ψ g‖ ^ 2 / 4 ≤ overlapFilterWeight ψ overlap η g := by
        rw [overlapFilterWeight, mul_comm 2 η, pow_mul]
        have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) hkeep 2
        nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖ψ g‖)]
      _ ≤ _ := Finset.single_le_sum (fun i _ => hweight i) (Finset.mem_univ g)
  have hpos : 0 < ∑ i, overlapFilterWeight ψ overlap η i :=
    lt_of_lt_of_le (by positivity) hGround
  have hbad : (∑ i ∈ Finset.univ.erase g, overlapFilterWeight ψ overlap η i) ≤ r ^ (2 * η) := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase g, ‖ψ i‖ ^ 2 * r ^ (2 * η) := by
        apply Finset.sum_le_sum
        intro i hi
        unfold overlapFilterWeight
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hleak i (Finset.ne_of_mem_erase hi)) _)
          (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have hmass := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset g Finset.univ)
          (fun i _ _ => sq_nonneg ‖ψ i‖)
        rw [hψ] at hmass
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass
          (by rw [mul_comm 2 η, pow_mul]; exact sq_nonneg _)
  refine ⟨hGround, (div_le_iff₀ hpos).2 (hbad.trans ?_)⟩
  calc
    r ^ (2 * η) = (4 * r ^ (2 * η) / ‖ψ g‖ ^ 2) * (‖ψ g‖ ^ 2 / 4) := by
      field_simp [hg.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hGround
      (by rw [mul_comm 2 η, pow_mul]; positivity)

end Qatlib.Papers.GroundStPrep17
