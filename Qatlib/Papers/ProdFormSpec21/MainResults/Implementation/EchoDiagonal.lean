/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoWords
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.SiteCenter
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonal Hamiltonians and their actual computational eigenbasis

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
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


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}


/-- A diagonal matrix of real entries as an operator on the full state space. -/
def data : (Fin D → ℝ) →ₗ[ℝ] Matrix (Fin D) (Fin D) ℂ where
  toFun f := Matrix.diagonal fun i => (f i:ℂ)
  map_add' f g := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  map_smul' r f := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Complex.real_smul]
    · simp [h]

/-- Diagonal matrix at a given entry. -/
theorem data_entry (f : Fin D → ℝ) (i l : Fin D) :
    data f i l = if i=l then (f i:ℂ) else 0 := by
  change Matrix.diagonal _ i l = _
  by_cases h : i = l
  · subst l
    simp
  · simp [h]

/-- This register basis does not depend on how the bits are labelled. -/
def basis (D : ℕ) := EuclideanSpace.basisFun (Fin D) ℂ

/-- Every real array gives all its own energies with multiplicity. -/
theorem spectrum (f : Fin D → ℝ) : Energies (data f) (basis D) f := by
  intro i
  ext j
  change (data f *ᵥ (basis D i).ofLp) j = (f i:ℂ) * (basis D i).ofLp j
  by_cases h : j=i
  · subst j
    simp [basis,EuclideanSpace.basisFun_apply,PiLp.single_apply,mulVec,dotProduct,data_entry]
  · simp [basis,EuclideanSpace.basisFun_apply,PiLp.single_apply,mulVec,dotProduct,data_entry,h]

/-- A coordinate bound in operator norm. -/
theorem data_bound {f : Fin D → ℝ} (hx : 0 ≤ x) (h : ∀ p, |f p| ≤ x) : ‖data f‖ ≤ x :=
  Diagonalizes.matrix_bound (spectrum f) hx (fun i => by simpa using h i)

/-- Every diagonal entry supplies a matching lower bound. -/
theorem data_lower (f : Fin D → ℝ) (i : Fin D) : |f i| ≤ ‖data f‖ := by
  have hh := (act (data f)).le_opNorm (basis D i)
  rw [act_norm,spectrum f i,norm_smul,(basis D).norm_eq_one,mul_one,mul_one] at hh
  simpa using hh

/-- The full-register Hamiltonian has norm exactly one, independently of register size. -/
theorem normalized (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :
    ‖data (level ρ)‖ = 1 := by
  refine le_antisymm (data_bound zero_le_one ?_) ?_
  · intro i
    obtain ⟨h₁,h₂⟩ := level_bounds ρ i
    exact abs_le.mpr ⟨by linarith,h₂⟩
  simpa only [level_top,abs_one] using data_lower (level ρ) (top ρ)

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
