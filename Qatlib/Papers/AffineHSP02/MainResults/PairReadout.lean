/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

@[expose] public section

/-!
# Cyclic-pair quantum readout

The pair outcome in [MooreEtAl2002], §3, keeps a cyclic index and its
successor, with the common factor required for a complete measurement.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.AffineHSP02.MainResults

variable {J : Type}

/-- The unnormalized instrument branch keeps the two indicated amplitudes. -/
noncomputable def pairBranch (next : J ≃ J) (ψ : J → ℂ) (u : J) (b : Bool) : ℂ :=
  ψ (if b then next u else u) / (Real.sqrt 2 : ℂ)

/-- Summing the two squared branch amplitudes gives half the sum of the
original squared amplitudes at the two adjacent indices. -/
theorem pair_branch_mass (next : J ≃ J) (ψ : J → ℂ) (u : J) :
    (∑ b : Bool, ‖pairBranch next ψ u b‖ ^ 2) =
      (‖ψ u‖ ^ 2 + ‖ψ (next u)‖ ^ 2) / 2 := by
  have hn : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  simp only [Fintype.sum_bool, pairBranch, Bool.false_eq_true, ite_false, ite_true,
    Complex.norm_div, div_pow, hn]
  ring

/-- The unnormalized branch masses sum to the input mass for any vector. -/
theorem pair_branch_complete [Fintype J] (next : J ≃ J) (ψ : J → ℂ) :
    (∑ u : J, ∑ b : Bool, ‖pairBranch next ψ u b‖ ^ 2) = ∑ u : J, ‖ψ u‖ ^ 2 := by
  simp_rw [pair_branch_mass, add_div, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Equiv.sum_comp next (fun u => ‖ψ u‖ ^ 2)]
  ring

/-- Flat input weights make the pair label uniform. -/
theorem pair_branch_uniform [Fintype J] (next : J ≃ J) (ψ : J → ℂ)
    (hψ : ∀ u, ‖ψ u‖ ^ 2 = 1 / (Fintype.card J : ℝ)) (u : J) :
    (∑ b : Bool, ‖pairBranch next ψ u b‖ ^ 2) = 1 / (Fintype.card J : ℝ) := by
  rw [pair_branch_mass, hψ, hψ]
  ring

/-- For a flat vector with complex phases (z), normalize the chosen branch
by the square root of the number of labels to get the two printed amplitudes. -/
theorem pair_branch_normalize [Fintype J] [Nonempty J] (next : J ≃ J)
    (ψ z : J → ℂ) (hψ : ∀ u, ψ u = z u / (Real.sqrt (Fintype.card J : ℝ) : ℂ))
    (u : J) (b : Bool) :
    (Real.sqrt (Fintype.card J : ℝ) : ℂ) * pairBranch next ψ u b =
      z (if b then next u else u) / (Real.sqrt 2 : ℂ) := by
  have hq : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (Real.sqrt (Fintype.card J : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  rw [pairBranch, hψ, ← mul_div_assoc, mul_div_cancel₀ _ hs]

/-- The cyclic adjacent label used by the source, including wraparound. -/
def cyclicSuccessor (q : ℕ) : ZMod q ≃ ZMod q := Equiv.addRight 1

/-- The cyclic successor never repeats the input when there are at least two labels. -/
theorem cyclic_successor_ne (q : ℕ) (hq : 1 < q) (u : ZMod q) :
    cyclicSuccessor q u ≠ u := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨hq⟩
  intro h
  change u + 1 = u at h
  have hu : u + 1 = u + 0 := h.trans (add_zero u).symm
  exact one_ne_zero (add_left_cancel hu)

end Qatlib.Papers.AffineHSP02.MainResults
