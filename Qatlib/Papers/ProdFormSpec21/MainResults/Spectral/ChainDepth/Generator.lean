/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Bonds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A local spin Hamiltonian with a mobile excitation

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

/-- Matrix of the bit permutation on one edge. -/
def shift (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun x y => if swapBits σ i x = y then 1 else 0

/-- The diagonal cost includes a uniform shift, making the energy
of the empty string equal to one after all n terms are added. -/
def price (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (x : Fin D) :=
  1 + 1/(n:ℝ) + occupied σ i x

/-- The edge generator is an exchange Laplacian, a penalty for an occupied
endpoint, and the uniform scalar shift. -/
def bond (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal (fun x => (price σ i x : ℂ)) - shift σ i

/-- Left multiplication swaps rows. -/
theorem shift_left (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n)
    (A : Matrix (Fin D) (Fin D) ℂ) (x y : Fin D) :
    (shift σ i * A) x y = A (swapBits σ i x) y := by
  simp [mul_apply, shift]

/-- Right multiplication swaps columns. -/
theorem shift_right (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n)
    (A : Matrix (Fin D) (Fin D) ℂ) (x y : Fin D) :
    (A * shift σ i) x y = A x (swapBits σ i y) := by
  simp only [mul_apply, shift, of_apply, swap_iff]
  simp

/-- The full action of the term on an arbitrary amplitude array. -/
theorem bond_action (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) (v : Fin D → ℂ)
    (x : Fin D) :
    (bond σ i *ᵥ v) x = (price σ i x : ℂ)*v x - v (swapBits σ i x) := by
  rw [bond, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp [mulVec, dotProduct, shift]

/-- The generator is unchanged by matrix transposition. -/
theorem bond_symmetric (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) :
    (bond σ i).IsSymm := by
  refine (isSymm_diagonal _).sub ?_
  ext x y
  simp only [shift, transpose_apply, of_apply, swap_iff (x := y)]
  by_cases h : y = swapBits σ i x
  · simp [h]
  simp [h, Ne.symm h]

/-- Every edge generator is Hermitian. -/
theorem bond_hermitian (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) :
    (bond σ i).IsHermitian := by
  rw [IsHermitian]
  ext x y
  have he : bond σ i y x = bond σ i x y :=
    congrArg (fun A : Matrix (Fin D) (Fin D) ℂ => A x y) (bond_symmetric σ i)
  rw [conjTranspose_apply, he]
  by_cases h : x = y <;> simp [bond, shift, h]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
