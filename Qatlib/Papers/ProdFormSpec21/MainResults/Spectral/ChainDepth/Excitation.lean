/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The one-excitation sector and its propagation front

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- Computational basis label with exactly the j-th bit set. -/
def point (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1)) :=
  σ.symm (fun q => decide (q = j))

/-- The position of the excitation can be recovered from the label. -/
theorem point_injective (σ : Fin D ≃ (Fin (n+1) → Bool)) : Function.Injective (point σ) := by
  intro p q h
  have he := congrFun (congrArg σ h) p
  simpa [point] using he

/-- Exchanging the bits transports the one excitation to the exchanged position. -/
theorem point_swap (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (j : Fin (n+1)) :
    swapBits σ i (point σ j) = point σ (exchange i j) := by
  apply σ.injective
  funext q
  have he : exchange i q = j ↔ q = exchange i j :=
    ⟨fun h => by rw [← h, exchange_twice], fun h => by rw [h, exchange_twice]⟩
  rw [swap_bits]
  simp [point, he]

/-- The amplitude at a site remains zero if both neighboring input coordinates vanish. -/
theorem zero_at (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (t : ℝ)
    (h : v (point σ j) = 0) (h' : v (point σ (exchange i j)) = 0) :
    (HamiltonianEvolution (bond σ i) t *ᵥ v) (point σ j) = 0 := by
  rw [advance σ i t h, point_swap, h', mul_zero]

/-- Empty one-excitation coordinates strictly to the right of r. -/
def Front (σ : Fin D ≃ (Fin (n+1) → Bool)) (r : ℕ) (v : Fin D → ℂ) :=
  ∀ j : Fin (n+1), r < j.val → v (point σ j) = 0

/-- Start with the single excitation at the first site. -/
theorem initial_front (σ : Fin D ≃ (Fin (n+1) → Bool)) :
    Front σ 0 (basis (point σ 0)) := by
  intro j hj
  have he : point σ j ≠ point σ 0 :=
    fun h => (ne_of_gt hj) (congrArg Fin.val (point_injective σ h))
  simp [basis, he]

/-- One pulse increases the propagation front by at most one. -/
theorem single_front (i : Fin n) (t : ℝ) (h : Front σ r v) :
    Front σ (r+1) (HamiltonianEvolution (bond σ i) t *ᵥ v) := by
  intro j hj
  have hw := speed i (exchange i j)
  rw [exchange_twice] at hw
  exact zero_at σ i t (h j (by omega)) (h _ (by omega))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
