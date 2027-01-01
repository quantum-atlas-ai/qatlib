/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Active counts and the unique all-zero leaf pattern

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

/-- Occupancies lie in the unit interval. -/
theorem active_bounds (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) (u : Fin D) :
    0 ≤ active σ p u ∧ active σ p u ≤ 1 := by
  unfold active
  split <;> norm_num

/-- Each bank contributes between zero and r terms. -/
theorem count_bounds (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) (u : Fin D) :
    0 ≤ count σ b u ∧ count σ b u ≤ r := by
  constructor
  · exact Finset.sum_nonneg (fun _ _ => (active_bounds _ _ _).1)
  refine (Finset.sum_le_sum (fun i _ => (active_bounds σ (b,i) u).2)).trans_eq ?_
  simp

/-- A single occupied leaf in the bank lowers its count by at least one. -/
theorem one_less {p : Bool × Fin r} (h : σ u (leaf p) = true) :
    count σ p.1 u + 1 ≤ r := by
  have hx : 1 ≤ ∑ i : Fin r, (1 - active σ (p.1,i) u) := by
    have hp : 1 - active σ (p.1,p.2) u = 1 := by simp [active, h]
    exact hp.ge.trans (Finset.single_le_sum (f := fun i => 1 - active σ (p.1,i) u)
      (fun i _ => sub_nonneg.mpr (active_bounds _ _ _).2) (Finset.mem_univ _))
  rw [Finset.sum_sub_distrib] at hx
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hx
  unfold count
  linarith

/-- The distinguished input label with a zero central bit. -/
def empty (σ : Fin D ≃ (Fin (r+r+1) → Bool)) := σ.symm (fun _ => false)

/-- All terms act in the distinguished sector, for either value of the central bit. -/
theorem full (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) : count σ b (empty σ) = r := by
  simp [count, active, empty]

/-- The only possible labels with no occupied leaf. -/
theorem alternatives (h : ∀ p, σ u (leaf p) = false) :
    u = empty σ ∨ u = flip σ (empty σ) := by
  have hx (j : Fin (r+r+1)) (hj : j ≠ 0) : σ u j = false := by
    obtain ⟨p, rfl⟩ := leaf_cover hj
    exact h p
  cases hc : σ u 0
  · left
    apply σ.injective
    funext j
    by_cases hj : j = 0
    · simp [hj, hc, empty]
    simp [hx j hj, empty]
  right
  apply σ.injective
  funext j
  by_cases hj : j = 0
  · simp [hj, hc, center, empty]
  rw [other hj, hx j hj]
  simp [empty]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
