/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coordinates of the exact sum of the ordered generators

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

/-- The true Hamiltonian, using every edge of the prescribed list. -/
def total (σ : Fin D ≃ (Fin (n+1) → Bool)) :=
  ((sweep n).flatten.map (bond σ)).sum

/-- A full reversed list sums to the sum over the finite edge type. -/
theorem edge_sum {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ((sweep n).flatten.map f).sum = ∑ i, f i := by
  rw [sweep_edges, List.map_reverse, List.sum_reverse,
    ← List.sum_toFinset f (List.nodup_finRange n)]
  have h : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [h]

/-- The physical Hamiltonian is Hermitian. -/
theorem total_hermitian (σ : Fin D ≃ (Fin (n+1) → Bool)) : (total σ).IsHermitian := by
  rw [total, ← labelled_sum]
  exact (labelled_hermitian (fun i _ => bond_hermitian σ i)).total

/-- Sum all diagonal terms exactly, including the scalar offset on the vacuum. -/
theorem price_sum (σ : Fin D ≃ (Fin (n+1) → Bool)) (hn : 0 < n) (x : Fin D) :
    ∑ i, price σ i x = n + 1 + penalty σ x := by
  simp only [price, Finset.sum_add_distrib, penalty, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

/-- Componentwise eigenvalue equation for the full Hamiltonian. -/
theorem total_action (σ : Fin D ≃ (Fin (n+1) → Bool)) (hn : 0 < n)
    (v : Fin D → ℂ) (x : Fin D) :
    (total σ *ᵥ v) x = ((n+1+penalty σ x:ℝ):ℂ)*v x - ∑ i, v (swapBits σ i x) := by
  rw [total, edge_sum, sum_mulVec, Finset.sum_apply]
  simp only [bond_action, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Complex.ofReal_sum, price_sum σ hn]

/-- The entire vacuum row is the row of the identity. -/
theorem vacuum_action (σ : Fin D ≃ (Fin (n+1) → Bool)) (hn : 0 < n)
    (v : Fin D → ℂ) : (total σ *ᵥ v) (vacuum σ) = v (vacuum σ) := by
  have he : penalty σ (vacuum σ) = 0 := by simp [penalty, occupied, vacuum]
  rw [total_action σ hn, he]
  simp only [swap_vacuum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
