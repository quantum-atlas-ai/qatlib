/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Euclidean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The source metric implication for physical repeated products
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- Equation (7) for the true product error and the two
state diagnostics in (5)–(6). The smallness condition is
the operator-norm condition in the source. -/
theorem source_metric (hl : ∀ i, (layers i).IsHermitian)
    (hv : ‖v‖ = 1) (t : ℝ) (L : ℕ)
    (hs : ‖step layers t^L-HamiltonianEvolution (∑ i, layers i) (L*t)‖ ≤
      1/Real.sqrt 2) :
    let ξ := reference layers t L v
    let ζ := digital layers t L v
    let E := ‖BornBridge.toEuclidean_fromVec ζ-BornBridge.toEuclidean_fromVec ξ‖
    fidelityDefect ξ ζ+(phaseDefect ξ ζ)^2/4 ≤ E^2 ∧
      E^2 ≤ 2*fidelityDefect ξ ζ+(phaseDefect ξ ζ)^2 := by
  dsimp only [fidelityDefect,phaseDefect]
  rw [← BornBridge.inner_euclidean_fromVec,digital_eq,reference_eq]
  have hh := sum_hermitian hl
  have hu := hamiltonianEvolution_unitary hh (L*t)
  have hw := Submonoid.pow_mem _ (step_unitary hl t) L
  apply euclidean_error ((act_unitary hu v).trans hv) ((act_unitary hw v).trans hv)
  rw [← act_sub]
  exact (act_le _ _).trans (by rw [hv,mul_one]; exact hs)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
