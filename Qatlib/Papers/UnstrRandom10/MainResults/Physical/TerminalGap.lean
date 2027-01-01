/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Terminal
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The terminal gap, with multiplicities

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- On vectors avoiding the zero site, all remaining diagonal entries contribute at least one. -/
theorem terminal_form (π : Equiv.Perm (Bits n)) (x : Bits n → ℝ)
    (hx : x (π (origin n)) = 0) :
    x ⬝ᵥ x ≤ qform (model π 1) x := by
  rw [qform,dotProduct,dotProduct]
  apply Finset.sum_le_sum
  intro i _
  change x i * x i ≤ x i * (model π 1 *ᵥ x) i
  rw [terminal_apply]
  by_cases hi : i = π (origin n)
  · simp [hi,hx]
  nlinarith [mul_le_mul_of_nonneg_right (cost_ge hi) (sq_nonneg (x i))]

/-- The next eigenvalue is at most one, by one bit of excitation. -/
theorem terminal_upper (π : Equiv.Perm (Bits n)) (i : Fin n) :
    upper (cost π) 1 ≤ 1 := by
  let h := field_hermitian (cost π) 1
  let j := π (turn i (origin n))
  have e : model π 1 *ᵥ ground h = 0 := by
    have he : low h = 0 := terminal_zero π
    simpa only [he,zero_smul] using! ground_eq h
  have hq := penalty h (Pi.single j 1)
  have hu : ground h j = 0 := terminal_support e (π.injective.ne (turn_ne _ _))
  have hd : field (cost π) 1 j j = 1 := by
    simp [field_diagonal,j,cost,turn_origin]
  rw [qform,single_dotProduct,single_dotProduct,single_dotProduct,Pi.single_eq_same,hu,
    mulVec_single_one,Matrix.col_apply,hd] at hq
  unfold upper
  simpa only [one_mul,mul_one,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using hq

/-- Exact separation of the lowest two levels at s=1. -/
theorem terminal_gap [NeZero n] (π : Equiv.Perm (Bits n)) : gap π 1 = 1 := by
  rw [gap,terminal_zero,sub_zero]
  refine le_antisymm (terminal_upper π 0) ?_
  apply second_site (field_hermitian (cost π) 1) (π (origin n))
  intro x hx
  rw [one_mul]
  exact terminal_form π x hx

/-- The minimum gap is at most one without any probabilistic assumption. -/
theorem min_le_one [NeZero n] (π : Equiv.Perm (Bits n)) : minGap π ≤ 1 :=
  (minGap_le π (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).trans_eq (terminal_gap π)

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
