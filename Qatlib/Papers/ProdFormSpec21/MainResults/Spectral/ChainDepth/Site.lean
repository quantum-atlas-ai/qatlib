/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Action on single-site observables outside an edge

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

/-- The inactive-site observable is invariant under the simultaneous permutation
of its two computational labels. -/
theorem site_invariant (σ : Fin D ≃ (Fin (n+1) → Bool)) (hj : j ∉ ends i)
    (B : Matrix Bool Bool ℂ) (x y : Fin D) :
    siteMatrix σ j B (swapBits σ i x) (swapBits σ i y) = siteMatrix σ j B x y := by
  have he : (∀ q : Fin (n+1), q ≠ j → σ (swapBits σ i x) q = σ (swapBits σ i y) q) ↔
      ∀ q : Fin (n+1), q ≠ j → σ x q = σ y q := by
    have hh : ∀ q, q ≠ j → exchange i q ≠ j := by
      intro q hq h
      exact hq ((exchange i).injective (h.trans (outside hj).symm))
    simp only [swap_bits]
    constructor
    · intro h q hq
      simpa only [exchange_twice] using h _ (hh q hq)
    exact fun h q hq => h _ (hh q hq)
  simp only [siteMatrix, of_apply, he]
  simp only [swap_bits, outside hj]

/-- Each edge is local in the full computational basis, including action on inputs
entangled with all other qubits. -/
theorem bond_local (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) :
    LocalOn σ (ends i) (bond σ i) := by
  intro j hj B
  have hp : Commute (shift σ i) (siteMatrix σ j B) := by
    show shift σ i * siteMatrix σ j B = siteMatrix σ j B * shift σ i
    ext x y
    rw [shift_left, shift_right]
    simpa only [swap_twice] using site_invariant σ hj B x (swapBits σ i y)
  apply Commute.sub_left _ hp
  show Matrix.diagonal _ * siteMatrix σ j B = siteMatrix σ j B * Matrix.diagonal _
  ext x y
  rw [diagonal_mul, mul_diagonal]
  by_cases he : ∀ q : Fin (n+1), q ≠ j → σ x q = σ y q
  · have hv : price σ i x = price σ i y := by
      apply price_eq
      intro q hq
      exact he q (fun eq => hj (eq ▸ hq))
    rw [hv, mul_comm]
  simp [siteMatrix, he]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
