/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Polynomial square filters for signed spectra

Lemma 14 of [Hamiltonian Decoded Quantum Interferometry](https://arxiv.org/abs/2510.07913v1)
interpolates the square root of a nonnegative function on the parity grid of a commuting
signed Pauli Hamiltonian. This module treats the Hamiltonian in its supplied joint eigenbasis.
-/

open Finset
open scoped BigOperators

namespace Qatlib.Papers.HamDecodedQI25.MainResults

/-- The energy after selecting `k` negative signs among `m` terms. -/
def signedEnergyNode (m : ℕ) (k : Fin (m + 1)) : ℝ := (m : ℝ) - 2 * (k.val : ℝ)

/-- Every sum of `m` signs lies on the parity grid, with node index equal to
the number of negative signs. -/
theorem signed_energy_mem_nodes (m : ℕ) (negative : Fin m → Bool) :
    ∃ k : Fin (m + 1), (∑ i, if negative i then (-1 : ℝ) else 1) = signedEnergyNode m k := by
  let s := univ.filter fun i : Fin m => negative i
  have hs : s.card ≤ m := by simpa using card_le_univ s
  refine ⟨⟨s.card, Nat.lt_succ_of_le hs⟩, ?_⟩
  calc
    _ = ∑ i : Fin m, ((1 : ℝ) - 2 * (if negative i then 1 else 0)) := by
      apply sum_congr rfl
      intro i _
      cases h : negative i <;> norm_num [h]
    _ = signedEnergyNode m ⟨s.card, Nat.lt_succ_of_le hs⟩ := by
      rw [sum_sub_distrib, ← mul_sum, sum_boole]
      simp [signedEnergyNode, s]

/-- A polynomial of degree at most the term count interpolates the square root of
the target on the signed energy grid. The target need only be nonnegative at the grid nodes. -/
theorem exists_polynomial_square_on_signed_grid (m : ℕ) (f : ℝ → ℝ)
    (hf : ∀ k, 0 ≤ f (signedEnergyNode m k)) :
    ∃ p : Polynomial ℝ, p.degree ≤ (m : WithBot ℕ) ∧
      ∀ k : Fin (m + 1), p.eval (signedEnergyNode m k) ^ 2 = f (signedEnergyNode m k) := by
  have hnodes : Set.InjOn (signedEnergyNode m) (univ : Finset (Fin (m + 1))) := by
    intro i _ j _ h
    apply Fin.ext
    have he : (i.val : ℝ) = (j.val : ℝ) := by
      dsimp [signedEnergyNode] at h
      linarith only [h]
    exact_mod_cast he
  let r := fun k : Fin (m + 1) => Real.sqrt (f (signedEnergyNode m k))
  refine ⟨Lagrange.interpolate univ (signedEnergyNode m) r, ?_, ?_⟩
  · simpa using Lagrange.degree_interpolate_le r hnodes
  · intro k
    rw [Lagrange.eval_interpolate_at_node r hnodes (mem_univ k)]
    exact Real.sq_sqrt (hf k)

/-- In the joint eigenbasis, squaring the polynomial spectral filter gives the
nonnegative target function applied to the signed Hamiltonian. -/
theorem exists_diagonal_polynomial_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (negative : ι → Fin m → Bool) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let energy : ι → ℝ := fun x => ∑ i, if negative x i then (-1 : ℝ) else 1
    ∃ p : Polynomial ℝ, p.degree ≤ (m : WithBot ℕ) ∧
      (Matrix.diagonal (fun x => p.eval (energy x))) ^ 2 = Matrix.diagonal (fun x => f (energy x)) := by
  obtain ⟨p, hdeg, hp⟩ :=
    exists_polynomial_square_on_signed_grid m f (fun k => hf (signedEnergyNode m k))
  dsimp only
  refine ⟨p, hdeg, ?_⟩
  rw [pow_two, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  obtain ⟨k, hk⟩ := signed_energy_mem_nodes m (negative x)
  simpa [hk, pow_two] using hp k

end Qatlib.Papers.HamDecodedQI25.MainResults
