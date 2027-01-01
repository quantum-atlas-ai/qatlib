/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The central bit and the two active-leaf counts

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

/-- Complement the central bit while keeping the two banks fixed. -/
def flip (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :=
  σ.symm (Function.update (σ u) 0 (!(σ u 0)))

/-- Sign of the central bit in the diagonal layer. -/
def sign (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) : ℝ :=
  if σ u 0 then -1 else 1

/-- The term is active exactly when its own leaf bit is zero. -/
def active (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) (u : Fin D) : ℝ :=
  if σ u (leaf p) then 0 else 1

/-- The number of active terms in one bank, regarded as a real scalar. -/
def count (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) (u : Fin D) :=
  ∑ i : Fin r, active σ (b, i) u

/-- The central bit changes value. -/
theorem center (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    σ (flip σ u) 0 = !(σ u 0) := by simp [flip]

/-- Every other bit is preserved. -/
theorem other (hj : j ≠ 0) (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    σ (flip σ u) j = σ u j := by simp [flip, hj]

/-- The central permutation is an involution. -/
theorem twice (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    flip σ (flip σ u) = u := by
  apply σ.injective
  funext j
  by_cases h : j = 0
  · simp [h, center]
  rw [other h, other h]

/-- Move an occurrence of the flip to the other label. -/
theorem flip_iff : flip σ u = v ↔ u = flip σ v :=
  ⟨fun h => by rw [← h, twice], fun h => by rw [h, twice]⟩

/-- The two eigenvalues of the central diagonal generator have opposite signs. -/
theorem opposite (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    sign σ (flip σ u) = -sign σ u := by
  simp only [sign, center]
  cases σ u 0 <;> norm_num

/-- The signed diagonal action squares to the identity on the center. -/
theorem sign_sq (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) :
    (sign σ u)^2 = 1 := by unfold sign; split <;> norm_num

/-- The two coupled labels have the same active leaves. -/
theorem active_flip (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (p : Bool × Fin r) (u : Fin D) :
    active σ p (flip σ u) = active σ p u := by rw [active, other (leaf_ne p), active]

/-- The layer strengths are constant on each pair. -/
theorem count_flip (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (b : Bool) (u : Fin D) :
    count σ b (flip σ u) = count σ b u := by simp only [count, active_flip]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
