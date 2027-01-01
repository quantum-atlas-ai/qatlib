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
# Removing the same occurrence from two presentations of the energy list

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Polynomial Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [DecidableEq V]

namespace Levels

/-- Match the two least factors and retain equality of the residual polynomials. -/
theorem match_least {μ ν : V → ℝ} {a b : Finset V} {i j : V}
    (hi : i ∈ a) (hj : j ∈ b)
    (hm : ∀ z ∈ a, μ i ≤ μ z) (hn : ∀ z ∈ b, ν j ≤ ν z)
    (h : ∏ x ∈ a, (X - C (μ x : ℂ)) = ∏ y ∈ b, (X - C (ν y : ℂ))) :
    μ i = ν j ∧
      ∏ x ∈ a.erase i, (X - C (μ x : ℂ)) = ∏ y ∈ b.erase j, (X - C (ν y : ℂ)) := by
  rw [← Finset.mul_prod_erase b _ hj] at h
  refine peel μ a hi hm (ν j) _ h ?_
  intro x hx
  simp only [eval_prod, eval_sub, eval_X, eval_C] at hx
  obtain ⟨y,hy,hxy⟩ := Finset.prod_eq_zero_iff.mp hx
  have he := Complex.ofReal_injective (sub_eq_zero.mp hxy)
  exact (hn y (Finset.mem_erase.mp hy).2).trans_eq he.symm

/-- Read both ordered levels from a separate labeled diagonalization. -/
theorem first_pair [Fintype V] [Nontrivial V] {H : Matrix V V ℂ} (h : H.IsHermitian)
    (ν : V → ℝ) {i j : V} (hne : j ≠ i) (hi : ∀ k, ν i ≤ ν k)
    (hj : ∀ k, k ≠ i → ν j ≤ ν k)
    (hf : H.charpoly = ∏ y, (X - C (ν y : ℂ))) :
    complexLow h = ν i ∧ h.eigenvalues (nextIndex V) = ν j ∧ separation h = ν j - ν i := by
  obtain ⟨h0,rest⟩ := match_least (μ := h.eigenvalues) (ν := ν)
    (Finset.mem_univ (bottomIndex V)) (Finset.mem_univ i)
    (fun z _ => least h z) (fun z _ => hi z) (h.charpoly_eq.symm.trans hf)
  obtain ⟨h1,_⟩ := match_least (μ := h.eigenvalues) (ν := ν)
    (Finset.mem_erase.mpr ⟨next_ne_bottom V, Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    (fun z hz => remaining h z (Finset.mem_erase.mp hz).1)
    (fun z hz => hj z (Finset.mem_erase.mp hz).1) rest
  exact ⟨h0,h1,by rw [separation, complexLow, h1, h0]⟩

end Levels

end Qatlib.Papers.AdiabPower02.MainResults.Physical
