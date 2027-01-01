/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonzero measurement probability with a zero tangent denominator

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Readout

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {α β γ η ξ : ℂ}
variable {v₀ v₁ w₀ w₁ r₀ r₁ : EuclideanSpace ℂ (Fin D)}
variable {j k₀ k₁ : Fin D}


/-- The lower bound on the in-phase probability in Appendix G does not
keep the ratio denominator away from zero. The unitary is a single Z pulse. -/
theorem singular :
    let U := HamiltonianEvolution QubitPauli.pauliZ (Real.pi/4)
    ‖response U 1‖^2 = 1/2 ∧ 2*‖response U 1‖^2-1 = 0 ∧
    2*‖response U Complex.I‖^2-1 = -1 := by
  have h := robust_signals 0 (Real.pi/4)
  rw [show rotatedEvolution 0 (Real.pi/4) =
      HamiltonianEvolution QubitPauli.pauliZ (Real.pi/4) by simp [rotatedEvolution],
    show 2*(Real.pi/4)=Real.pi/2 by ring,Real.cos_pi_div_two,Real.sin_pi_div_two,
    mul_zero,Real.cos_zero,mul_one] at h
  exact ⟨by linarith only [h.1],h⟩

/-- The relative-phase convention agrees with the actual measurements,
including the point where a ratio readout is undefined. -/
theorem vertical :
    let U := HamiltonianEvolution QubitPauli.pauliZ (Real.pi/4)
    signal U (computational 0) (computational 1) = -Complex.I := by
  intro U
  change ((2*‖response U 1‖^2-1:ℝ):ℂ) +
    ((2*‖response U Complex.I‖^2-1:ℝ):ℂ)*Complex.I = _
  rw [singular.2.1,singular.2.2]
  simp

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
