/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.ComplexLevels
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading ordered levels with multiplicity from a factorization

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Polynomial Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [DecidableEq V]

namespace Levels

/-- The least listed level equals the specified lowest root. Removing precisely one
index cancels precisely one factor, also in the presence of multiplicities. -/
theorem peel (μ : V → ℝ) (s : Finset V) {i : V} (hi : i ∈ s)
    (hmin : ∀ j ∈ s, μ i ≤ μ j) (a : ℝ) (p : ℂ[X])
    (hf : ∏ j ∈ s, (X - C (μ j : ℂ)) = (X - C (a : ℂ)) * p)
    (hp : ∀ x : ℝ, p.eval (x : ℂ) = 0 → a ≤ x) :
    μ i = a ∧ ∏ j ∈ s.erase i, (X - C (μ j : ℂ)) = p := by
  have hroot := congrArg (Polynomial.eval (a : ℂ)) hf
  simp only [Polynomial.eval_prod, eval_sub, eval_X, eval_C, eval_mul, sub_self, zero_mul] at hroot
  obtain ⟨j,hj,hz⟩ := Finset.prod_eq_zero_iff.mp hroot
  have ha : a = μ j := Complex.ofReal_injective (sub_eq_zero.mp hz)
  have hle := (hmin j hj).trans_eq ha.symm
  rw [← Finset.mul_prod_erase s _ hi] at hf
  have hv := congrArg (Polynomial.eval (μ i : ℂ)) hf
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hv
  have he : μ i = a := by
    rcases mul_eq_zero.mp hv.symm with h|h
    · exact Complex.ofReal_injective (sub_eq_zero.mp h)
    exact le_antisymm hle (hp _ h)
  rw [he] at hf
  exact ⟨he, mul_left_cancel₀ (X_sub_C_ne_zero _) hf⟩

variable [Fintype V] [Nonempty V] {H : Matrix V V ℂ}

/-- The last index of the Hermitian eigenvalue list gives the least energy. -/
theorem least (h : H.IsHermitian) (i : V) : complexLow h ≤ h.eigenvalues i := by
  apply h.eigenvalues₀_antitone
  change (ordering V).symm i ≤ (ordering V).symm (bottomIndex V)
  rw [bottomIndex, Equiv.symm_apply_apply]
  change ((ordering V).symm i).val ≤ Fintype.card V - 1
  omega

/-- Removing that single index leaves the penultimate level at the bottom. -/
theorem remaining (h : H.IsHermitian) (i : V) (hi : i ≠ bottomIndex V) :
    h.eigenvalues (nextIndex V) ≤ h.eigenvalues i := by
  apply h.eigenvalues₀_antitone
  change (ordering V).symm i ≤ (ordering V).symm (nextIndex V)
  have hn := (ordering V).symm.injective.ne hi
  rw [bottomIndex, Equiv.symm_apply_apply] at hn
  rw [nextIndex, Equiv.symm_apply_apply]
  have hval : ((ordering V).symm i).val ≠ Fintype.card V - 1 := fun e => hn (Fin.ext e)
  change ((ordering V).symm i).val ≤ Fintype.card V - 2
  omega

/-- The physical ordered gap of a complex Hermitian Hamiltonian. -/
def separation (h : H.IsHermitian) : ℝ :=
  h.eigenvalues (nextIndex V) - complexLow h

end Levels

end Qatlib.Papers.AdiabPower02.MainResults.Physical
