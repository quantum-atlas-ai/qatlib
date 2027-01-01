/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EchoEnergy
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DataLocal
public import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lifting a two-dimensional Hamiltonian to a chosen physical qubit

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


namespace OneSite



/-- The same local block on every value of all spectator registers. -/
def repeatBlock {K : Type} [Fintype K] [DecidableEq K] (d : Fin D ≃ Fin 2 × K) :
    Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ where
  toFun U := reindexAlgEquiv ℂ ℂ d.symm (blockDiagonal (fun _ : K => U))
  map_zero' := by
    rw [show blockDiagonal (fun _ : K => (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 from
      blockDiagonal_zero,map_zero]
  map_one' := by
    rw [show blockDiagonal (fun _ : K => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 from
      blockDiagonal_one,map_one]
  map_add' U V := by
    rw [← map_add]
    exact congrArg _ (blockDiagonal_add (fun _ : K => U) (fun _ => V))
  map_mul' U V := by
    rw [← map_mul]
    exact congrArg _ (blockDiagonal_mul (fun _ : K => U) (fun _ => V))
  commutes' z := by
    rw [← AlgEquiv.commutes (reindexAlgEquiv ℂ ℂ d.symm)]
    apply congrArg
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (blockDiagonal_smul z (1 : K → Matrix (Fin 2) (Fin 2) ℂ)).trans (by
      rw [blockDiagonal_one])
  map_star' U := by
    simp only [coe_reindexAlgEquiv,Matrix.star_eq_conjTranspose,conjTranspose_reindex,
      blockDiagonal_conjTranspose]

/-- Put bit j first and retain all other bits in order. -/
def split (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1)) :
    Fin D ≃ Fin 2 × (Fin n → Bool) :=
  (σ.trans (Fin.insertNthEquiv (fun _ => Bool) j).symm).trans
    (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _))

/-- Physical action at site j for an arbitrary choice of the computational basis. -/
abbrev place (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1)) :=
  repeatBlock (split σ j)

/-- Pulling a gate through the site labelling preserves the operator norm bound. -/
theorem bound (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖place σ j U‖ ≤ ‖U‖ :=
  NonUnitalStarAlgHom.norm_apply_le (place σ j) U

/-- The lifted exponential is the exponential of the lifted Hamiltonian. -/
theorem evolution (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    place σ j (HamiltonianEvolution U t) = HamiltonianEvolution (place σ j U) t := by
  have hc : Continuous ⇑(place σ j) :=
    AddMonoidHomClass.continuous_of_bound (place σ j) 1 (by
      simpa only [one_mul] using! NonUnitalStarAlgHom.nnnorm_apply_le (place σ j))
  unfold HamiltonianEvolution
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (place σ j) hc
    _ (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _),map_smul]

end OneSite

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
