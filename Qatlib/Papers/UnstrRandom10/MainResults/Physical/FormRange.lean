/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Entries
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounds for the kinetic and diagonal quadratic forms

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- A potential whose entries lie in the Hamming range. -/
def InRange (c : Bits n → ℝ) := ∀ x, 0 ≤ c x ∧ c x ≤ n

/-- Every scrambled Hamming potential has the required range. -/
theorem cost_range (π : Equiv.Perm (Bits n)) : InRange (cost π) := by
  intro x
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (weight_le _)⟩

/-- The symmetric product in one spin direction is bounded by the whole mass. -/
theorem flip_form (i : Fin n) (u : Bits n → ℝ) :
    |∑ x, u x * u (turn i x)| ≤ u ⬝ᵥ u := by
  have h : (∑ x, u (turn i x) * u (turn i x)) = ∑ x, u x * u x :=
    Equiv.sum_comp (turnPerm i) (fun x => u x * u x)
  calc
    _ ≤ ∑ x, |u x * u (turn i x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (u x * u x + u (turn i x) * u (turn i x))/2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (u x + u (turn i x)),sq_nonneg (u x - u (turn i x))]
    _ = u ⬝ᵥ u := by
        rw [← Finset.sum_div,Finset.sum_add_distrib,h,dotProduct]
        ring

/-- Counting a contribution for each coordinate bounds the total hopping. -/
theorem hop_bound (u : Bits n → ℝ) :
    |u ⬝ᵥ (hops n *ᵥ u)| ≤ (n:ℝ) * (u ⬝ᵥ u) := by
  conv_lhs =>
    rw [dotProduct]
    simp only [hops_action, Finset.mul_sum]
    rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin n, |∑ x, u x * u (turn i x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, u ⬝ᵥ u := Finset.sum_le_sum fun i _ => flip_form i u
    _ = _ := by simp

/-- The kinetic energies lie between zero and n in Rayleigh form. -/
theorem kinetic_bound (u : Bits n → ℝ) :
    0 ≤ qform (kinetic n) u ∧ qform (kinetic n) u ≤ (n:ℝ) * (u ⬝ᵥ u) := by
  obtain ⟨h,k⟩ := abs_le.mp (hop_bound u)
  simp only [qform,kinetic,smul_mulVec,sub_mulVec,one_mulVec,dotProduct_smul,
    dotProduct_sub,smul_eq_mul]
  constructor <;> linarith

/-- The same Rayleigh bound for every admissible diagonal potential. -/
theorem diagonal_bound (hc : InRange c) (u : Bits n → ℝ) :
    0 ≤ qform (diagonal c) u ∧ qform (diagonal c) u ≤ (n:ℝ) * (u ⬝ᵥ u) := by
  simp only [qform,dotProduct,mulVec_diagonal]
  rw [Finset.mul_sum]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    nlinarith [mul_nonneg (hc i).1 (sq_nonneg (u i))]
  · apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_le_mul_of_nonneg_right (hc i).2 (sq_nonneg (u i))]

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
