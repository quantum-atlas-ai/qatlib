/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.FirstFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral ordering for a two-dimensional block below a flat band

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Polynomial Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {H : Matrix V V ℂ}

namespace Levels

/-- Any real root of the remaining unit-energy factor is one. -/
theorem unit_root {x : ℝ} {k : ℕ}
    (h : Polynomial.eval (x : ℂ) ((X - C (1 : ℂ)) ^ k) = 0) : x = 1 := by
  rw [eval_pow, eval_sub, eval_X, eval_C] at h
  exact_mod_cast sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)

/-- Two low factors and a band at one identify the first two energies in the
entire matrix, including the case where the upper level equals the band. -/
theorem rank_two (h : H.IsHermitian) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) (k : ℕ)
    (hf : H.charpoly = (X - C (1 : ℂ)) ^ k *
      ((X - C (a : ℂ)) * (X - C (b : ℂ)))) :
    complexLow h = a ∧ h.eigenvalues (nextIndex V) = b ∧ separation h = b - a := by
  let p := (X - C (1 : ℂ)) ^ k
  have hf' : ∏ j, (X - C (h.eigenvalues j : ℂ)) =
      (X - C (a : ℂ)) * ((X - C (b : ℂ)) * p) := by
    refine h.charpoly_eq.symm.trans ?_
    rw [hf, mul_comm, mul_assoc]
  have ht : ∀ x : ℝ, Polynomial.eval (x : ℂ) p = 0 → b ≤ x := by
    intro x hx
    rw [unit_root hx]
    exact hb
  have hr : ∀ x : ℝ, Polynomial.eval (x : ℂ) ((X - C (b : ℂ)) * p) = 0 → a ≤ x := by
    intro x hx
    rw [eval_mul, eval_sub, eval_X, eval_C] at hx
    rcases mul_eq_zero.mp hx with h1|h2
    · exact hab.trans_eq (Complex.ofReal_injective (sub_eq_zero.mp h1)).symm
    exact hab.trans (ht _ h2)
  obtain ⟨ha,hx⟩ := peel h.eigenvalues _ (Finset.mem_univ (bottomIndex V))
    (fun j _ => least h j) a _ hf' hr
  obtain ⟨hc,_⟩ := peel h.eigenvalues _ (Finset.mem_erase.mpr
    ⟨next_ne_bottom V, Finset.mem_univ _⟩)
    (fun j hj => remaining h j (Finset.mem_erase.mp hj).1) b p hx ht
  exact ⟨ha, hc, by rw [separation, complexLow, ha, hc]⟩

end Levels

end Qatlib.Papers.AdiabPower02.MainResults.Physical
