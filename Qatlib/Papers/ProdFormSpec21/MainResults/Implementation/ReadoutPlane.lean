/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutSignal
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinEcho
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized orthogonal states of Appendix G in the isospectral circuit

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


/-- Companion basis vector in dimension two. -/
def other (i : Fin 2) : Fin 2 := 1-i

/-- Normalized orthogonal component with its physical complex phase. -/
def companion (δ : ℝ) (i : Fin 2) := Complex.I • conjugateBasis δ (other i)

/-- The two-dimensional basis rotation exchanges the computational labels. -/
theorem basis_expansion (δ : ℝ) (i : Fin 2) :
    conjugateBasis δ i = (Real.cos δ:ℂ) • computational i +
      (-(Real.sin δ:ℂ)*Complex.I) • computational (other i) := by
  change act (HamiltonianEvolution QubitPauli.pauliX δ) (computational i) = _
  rw [pulse_x_formula,map_add,_root_.add_apply,map_smul,map_smul,_root_.smul_apply,
    _root_.smul_apply,act_one]
  have hx : act QubitPauli.pauliX (computational i) = computational (other i) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact x_interchange.1
    exact x_interchange.2
  rw [hx]

/-- The actual overlap defect is the squared sine on both lines. -/
theorem defect (δ : ℝ) (i : Fin 2) :
    1-‖⟪computational i,conjugateBasis δ i⟫_ℂ‖^2 = Real.sin δ^2 := by
  have hn : i ≠ other i := by rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  rw [basis_expansion,inner_add_right,inner_smul_right,inner_smul_right,
    computational.inner_eq_zero hn,self_overlap (computational.orthonormal.1 _),
    mul_zero,add_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [Real.sin_sq_add_cos_sq δ]

/-- Complex scalar identity needed to invert the two basis rotations. -/
theorem inverse_rotation {c s : ℂ} (h : s^2+c^2=1) (v w : EuclideanSpace ℂ (Fin D)) :
    c • (c • v + (-s*Complex.I) • w) +
    s • (Complex.I • (c • w + (-s*Complex.I) • v)) = v := by
  have hi : Complex.I^2 = -1 := Complex.I_sq
  rw [smul_add,smul_smul,smul_smul,smul_smul,smul_add,smul_smul,smul_smul]
  have he : s*Complex.I*(-s*Complex.I) = s^2 := by
    rw [show s*Complex.I*(-s*Complex.I) = -s^2*Complex.I^2 by ring,hi]
    ring
  rw [he]
  linear_combination (norm := module) h • v

/-- Decomposition on the two rotated energy lines, in the source phase convention. -/
theorem resolved (δ : ℝ) (i : Fin 2) :
    ‖companion δ i‖ = 1 ∧ ⟪conjugateBasis δ i,companion δ i⟫_ℂ = 0 ∧
    computational i = (Real.cos δ:ℂ) • conjugateBasis δ i +
      (Real.sin δ:ℂ) • companion δ i := by
  have hn : i ≠ other i := by rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  have hh : other (other i) = i := by rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  unfold companion
  refine ⟨by rw [norm_smul,Complex.norm_I,(conjugateBasis δ).norm_eq_one,one_mul],?_,?_⟩
  · rw [inner_smul_right,(conjugateBasis δ).inner_eq_zero hn,mul_zero]
  rw [basis_expansion,basis_expansion,hh]
  symm
  apply inverse_rotation
  exact_mod_cast Real.sin_sq_add_cos_sq δ

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
