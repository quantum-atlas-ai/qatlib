/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic

/-!
# The permutation count in the scrambled-cost distance bound

[FarhiGoldstoneGutmannNagaj2008], §III, Lemma 1, compares a permutation with its
composition with a transposition. Their static Hamiltonians differ on two diagonal
entries. Reindexing the amplitudes of an arbitrary normalized state for each permutation
gives the factorial multiplicity in the instantaneous bound. Deriving the change of
squared distance along the continuous-time evolutions is a separate step.
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults

/-- The static diagonal cost after scrambling the assignment labels by π. -/
def scrambledCost {N : ℕ} (h : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun z => (h (π.symm z) : ℂ))

/-- Swapping the preimages zero and a changes only their two diagonal energies,
before multiplication by the oracle schedule. -/
theorem scrambled_cost_swap {N : ℕ} [NeZero N] (h : Fin N → ℝ) (h0 : h 0 = 0)
    (π : Equiv.Perm (Fin N)) (a : Fin N) :
    scrambledCost h π - scrambledCost h ((Equiv.swap 0 a).trans π) =
      Matrix.diagonal (fun z => if z = π a then (h a : ℂ)
        else if z = π 0 then -(h a : ℂ) else 0) := by
  classical
  rw [scrambledCost, scrambledCost, Matrix.diagonal_sub]
  congr 1
  funext z
  obtain ⟨u, rfl⟩ := π.surjective z
  by_cases hua : u = a
  · subst u; simp [h0]
  · by_cases huz : u = 0
    · subst u; simp [hua, h0]
    · simp [hua, huz, Equiv.swap_apply_of_ne_of_ne huz hua]

/-- Summing the two amplitude terms over ordered permutation/transposition pairs counts
each state's contribution twice. The all-zero transposition has zero weight if h(0)=0. -/
theorem permutation_flux_sum {N : ℕ} [NeZero N] (h : Fin N → ℝ)
    (ψ : Equiv.Perm (Fin N) → Fin N → ℂ)
    (hψ : ∀ π, ∑ i, ‖ψ π i‖ ^ 2 = 1) :
    (∑ π : Equiv.Perm (Fin N), ∑ a : Fin N,
        h a * (‖ψ π (π a)‖ +
          ‖ψ (π * Equiv.swap 0 a) ((π * Equiv.swap 0 a) a)‖)) ≤
      2 * N.factorial * Real.sqrt (∑ a, h a ^ 2) := by
  classical
  let f (π : Equiv.Perm (Fin N)) (a : Fin N) := h a * ‖ψ π (π a)‖
  have hrow (π : Equiv.Perm (Fin N)) : ∑ a, f π a ≤ Real.sqrt (∑ a, h a ^ 2) := by
    have he : ∑ a, ‖ψ π (π a)‖ ^ 2 = 1 := (Equiv.sum_comp π (fun i => ‖ψ π i‖ ^ 2)).trans (hψ π)
    simpa only [f, he, Real.sqrt_one, mul_one] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ h (fun a => ‖ψ π (π a)‖)
  have hother : (∑ π : Equiv.Perm (Fin N), ∑ a : Fin N, f (π * Equiv.swap 0 a) a) =
      ∑ π : Equiv.Perm (Fin N), ∑ a : Fin N, f π a := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun π a => f π a)]
    apply Finset.sum_congr rfl
    intro a _
    exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 a)) (fun π => f π a)
  have hall := Finset.sum_le_sum (s := Finset.univ) fun π _ => hrow π
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hall
  simp_rw [mul_add, Finset.sum_add_distrib]
  change _ + (∑ π : Equiv.Perm (Fin N), ∑ a : Fin N, f (π * Equiv.swap 0 a) a) ≤ _
  rw [hother]
  change (∑ π : Equiv.Perm (Fin N), ∑ a : Fin N, f π a) + _ ≤ _
  linarith

/-- With the source root-mean-square cost, the ordered-pair amplitude estimate has
factorial prefactor 4 N! and the square root of N−1 from Eq. (15). -/
theorem permutation_flux_rms {N : ℕ} [NeZero N] (hN : 1 < N) (h : Fin N → ℝ)
    (ψ : Equiv.Perm (Fin N) → Fin N → ℂ) (hnorm : ∀ π, ∑ i, ‖ψ π i‖ ^ 2 = 1) :
    2 * (∑ π : Equiv.Perm (Fin N), ∑ a : Fin N, h a *
      (‖ψ π (π a)‖ + ‖ψ (π * Equiv.swap 0 a) ((π * Equiv.swap 0 a) a)‖)) ≤
      4 * Real.sqrt ((∑ a, h a ^ 2) / (N - 1 : ℝ)) * N.factorial * Real.sqrt (N - 1 : ℝ) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hg : 0 < Real.sqrt (N - 1 : ℝ) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  calc
    _ ≤ 2 * (2 * N.factorial * Real.sqrt (∑ a, h a ^ 2)) :=
      mul_le_mul_of_nonneg_left (permutation_flux_sum h ψ hnorm) (by norm_num)
    _ = _ := by field_simp [hg.ne']; ring

end Qatlib.Papers.AdiabaticFail05.MainResults
