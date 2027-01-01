/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact action of a nearest-neighbor pulse on coordinate amplitudes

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

/-- Phase of an eigenvector of energy E under one pulse of duration t. -/
def rotate (t E : ℝ) := Complex.exp (-Complex.I * (t:ℂ) * E)

/-- The ordinary transpose suffices to evaluate a bilinear row observable
because the edge Hamiltonian is symmetric in the computational basis. -/
theorem row_phase (ha : A.IsSymm) (he : A *ᵥ u = (E:ℂ) • u)
    (t : ℝ) (v : Fin D → ℂ) :
    u ⬝ᵥ (HamiltonianEvolution A t *ᵥ v) = rotate t E * (u ⬝ᵥ v) := by
  have hx := Qatlib.Papers.AnalogDigital96.MainResults.hamiltonianEvolution_eigenvector
    A u E t he
  have hs : (HamiltonianEvolution A t)ᵀ = HamiltonianEvolution A t := by
    rw [HamiltonianEvolution, ← Matrix.exp_transpose, transpose_smul, ha.eq]
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, hx, smul_dotProduct]
  rfl

/-- The sum of the two output amplitudes has one phase. -/
theorem plus_action (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n)
    (t : ℝ) (v : Fin D → ℂ) (x : Fin D) :
    let z := HamiltonianEvolution (bond σ i) t *ᵥ v
    z x + z (swapBits σ i x) = rotate t (price σ i x-1) * (v x + v (swapBits σ i x)) := by
  simpa only [basis, add_dotProduct, single_dotProduct, one_mul] using
    row_phase (bond_symmetric σ i) (plus_mode σ i x) t v

/-- The difference of the output amplitudes has the other phase. -/
theorem minus_action (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n)
    (t : ℝ) (v : Fin D → ℂ) (x : Fin D) :
    let z := HamiltonianEvolution (bond σ i) t *ᵥ v
    z x - z (swapBits σ i x) = rotate t (price σ i x+1) * (v x - v (swapBits σ i x)) := by
  simpa only [basis, sub_dotProduct, single_dotProduct, one_mul] using
    row_phase (bond_symmetric σ i) (minus_mode σ i x) t v

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
