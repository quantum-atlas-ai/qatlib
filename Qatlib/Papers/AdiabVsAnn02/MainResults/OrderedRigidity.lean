/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedSeparation
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Consequences of a positive ordered gap

Where the bottom eigenvalue is simple, all normalized real
minimizers have the same squared components. Only at such points
is uniqueness of the ground-state distribution needed.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Coherent
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Every ground distribution at a simple lowest eigenvalue agrees
with the chosen eigenvector. Each normalized orthogonal competitor
then bounds the actual eigenvalue gap from above. -/
theorem rigid (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι)
    (hg : 0 < lowTwoGapD A ha) :
    ∃ u : ι → ℝ, Ground A u ∧ A *ᵥ u = mean u A • u ∧
      (∀ x : ι → ℝ, Ground A x → ∀ i, (u i)^2 = (x i)^2) ∧
      (∀ y : ι → ℝ, (∑ i, (y i)^2) = 1 → u ⬝ᵥ y = 0 →
        lowTwoGapD A ha ≤ mean y A - mean u A) := by
  obtain ⟨u,hu,he,hp⟩ := separated ha hc
  refine ⟨u,hu,he,?_,?_⟩
  · intro x hx i
    have hs : 1-(u ⬝ᵥ x)^2 ≤ 0 := by
      apply le_of_mul_le_mul_left _ hg
      linarith only [hp x hx.1,hx.2 u hu.1]
    have hz : ∑ j, (x j-(u ⬝ᵥ x)*u j)^2 = 0 :=
      le_antisymm ((deficit hu.1 hx.1).trans_le hs) (sum_nonneg fun _ _ => sq_nonneg _)
    have ha' : (u ⬝ᵥ x)^2 = 1 := by linarith only [hz,deficit hu.1 hx.1]
    have hi : x i = (u ⬝ᵥ x)*u i := sub_eq_zero.mp
      (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ i)))
    rw [hi,mul_pow,ha',one_mul]
  · intro y hy ho
    have h := hp y hy
    rw [ho] at h
    linarith only [h]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
