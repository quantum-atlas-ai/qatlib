/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Isolated
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Degree
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WeightedReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cancelling ordered family with a constant spectral gap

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

/-- The original ordered chain, before choosing any approximation, has a
simple eigenvalue at one, unit gap, a bounded local decomposition and (18). -/
theorem eligible (σ : Fin D ≃ (Fin (n+1) → Bool)) (hn : 0 < n) :
    ∃ (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (u : Fin D → ℝ) (i : Fin D),
      Energies ((sweep n).flatten.map (bond σ)).sum e u ∧ u i = 1 ∧
      (∀ j, j ≠ i → 2 ≤ u j) ∧ EnergyGap u {i} 1 ∧
      Cancels (labelledLayers (bond σ) (sweep n)) (e i) := by
  have he := hermitian_basis (total_hermitian σ)
  obtain ⟨i, hx, hu, hg⟩ := isolated hn he
  exact ⟨_, _, i, he, hx, hu, hg, labelled_real_cancels
    (fun i _ => bond_hermitian σ i) (fun i _ => bond_symmetric σ i) he one_pos hg⟩

/-- At every length the label model is realized by the full bit register. -/
def register (n : ℕ) : Fin (2^(n+1)) ≃ (Fin (n+1) → Bool) :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Fin (n+1) → Bool) = 2^(n+1) by simp)).symm

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
