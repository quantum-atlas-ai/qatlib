/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symmetric and antisymmetric modes of an adjacent exchange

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

/-- A computational coordinate vector, without any choice of state normalization. -/
def basis (x : Fin D) : Fin D → ℂ := Pi.single x 1

/-- Swapping the test index is equivalent to swapping the coordinate label. -/
theorem basis_swap (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x y : Fin D) :
    basis x (swapBits σ i y) = basis (swapBits σ i x) y := by
  simp only [basis, Pi.single_apply, swap_iff]

/-- On a coordinate vector the generator couples exactly the two exchanged labels. -/
theorem bond_basis (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) :
    bond σ i *ᵥ basis x = (price σ i x:ℂ) • basis x - basis (swapBits σ i x) := by
  funext y
  rw [bond_action, basis_swap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : y = x
  · rw [h]
  simp [basis, h]

/-- Sum mode of the two computational labels. -/
theorem plus_mode (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) :
    bond σ i *ᵥ (basis x + basis (swapBits σ i x)) =
      ((price σ i x-1:ℝ):ℂ) • (basis x + basis (swapBits σ i x)) := by
  have he : price σ i (swapBits σ i x) = price σ i x := by rw [price, occupied_swap, price]
  rw [mulVec_add, bond_basis, bond_basis, he, swap_twice]
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Difference mode of the two computational labels. -/
theorem minus_mode (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) :
    bond σ i *ᵥ (basis x - basis (swapBits σ i x)) =
      ((price σ i x+1:ℝ):ℂ) • (basis x - basis (swapBits σ i x)) := by
  have he : price σ i (swapBits σ i x) = price σ i x := by rw [price, occupied_swap, price]
  rw [mulVec_sub, bond_basis, bond_basis, he, swap_twice]
  funext y
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_one]
  ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
