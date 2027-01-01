/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The extra imaginary multiplier in the quadrature amplitude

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


/-- The printed bracket multiplying the first residual weight in Appendix G. -/
def printedFirst (δ : ℝ) :=
  Complex.I*⟪companion δ 0,conjugateBasis δ 1⟫_ℂ +
    Complex.I*⟪conjugateBasis δ 1,companion δ 0⟫_ℂ

/-- The bracket obtained by using the actual coefficient of the first input. -/
def correctedFirst (δ : ℝ) :=
  Complex.I*⟪companion δ 0,conjugateBasis δ 1⟫_ℂ +
    ⟪conjugateBasis δ 1,companion δ 0⟫_ℂ

/-- The other printed bracket, multiplying the second residual weight. -/
def printedSecond (δ : ℝ) :=
  Complex.I*⟪conjugateBasis δ 0,companion δ 1⟫_ℂ +
    ⟪companion δ 1,conjugateBasis δ 0⟫_ℂ

/-- Explicit evaluation on two normalized complementary states. -/
theorem brackets (δ : ℝ) :
    printedFirst δ = 0 ∧ correctedFirst δ = 1+Complex.I ∧ printedSecond δ = -1-Complex.I := by
  have h₀ : other 0 = 1 := rfl
  have h₁ : other 1 = 0 := rfl
  simp only [printedFirst,correctedFirst,printedSecond,companion,h₀,h₁,inner_smul_left,
    inner_smul_right,self_overlap ((conjugateBasis δ).orthonormal.1 _),
    mul_one,Complex.conj_I,mul_neg,Complex.I_mul_I]
  constructor
  · ring
  constructor <;> ring

/-- Approximation to the complex amplitude at total duration π with a selectable
first bracket. Both residual square roots are supplied by the actual overlaps. -/
def expansionAtPi (δ : ℝ) (q : ℂ) :=
  let s := ((Real.sqrt (1-‖⟪computational 0,conjugateBasis δ 0⟫_ℂ‖^2):ℝ):ℂ)
  let t := ((Real.sqrt (1-‖⟪computational 1,conjugateBasis δ 1⟫_ℂ‖^2):ℝ):ℂ)
  (phase (-Real.pi) + Complex.I*phase Real.pi +
    s*phase Real.pi*q + t*phase (-Real.pi)*printedSecond δ)/2

/-- The exact circuit at time π and both first-order expansions. -/
theorem comparison (hδ : 0 < δ) (hd : δ < Real.pi) (hL : (L:ℝ)*δ = Real.pi) :
    let r := response (productStep δ conjugateList ^ L) Complex.I
    r = expansionAtPi δ (correctedFirst δ) ∧
    expansionAtPi δ (printedFirst δ) - r = (Real.sin δ:ℂ)*(1+Complex.I)/2 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ hd
  obtain ⟨h₀,h₁,h₂⟩ := brackets δ
  dsimp only
  rw [rotated_power,hL,rotated_quadrature,h₀,h₁]
  simp only [expansionAtPi,defect,Real.sqrt_sq hs.le,h₂,Real.sin_pi,Real.cos_pi,phase_trig,
    Real.sin_neg,Real.cos_neg,Complex.ofReal_zero,Complex.ofReal_neg,Complex.ofReal_one]
  constructor <;> ring

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
