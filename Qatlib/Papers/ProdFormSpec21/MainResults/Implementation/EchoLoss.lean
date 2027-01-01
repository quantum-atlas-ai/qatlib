/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cubic deficit of the full-register product from the unit-speed bound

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
open PhaseCircuit


/-- The spectator generator stays in the interval from a quarter to a half. -/
theorem offset_bound (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :
    ‖offset ρ‖ ≤ 1/2 := by
  apply data_bound (by norm_num)
  intro i
  obtain ⟨h₁,h₂,_⟩ := drop_bounds (word ρ i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Adding the commuting spectator rotations costs at most half the step. -/
theorem offset_cost (ρ : Fin D ≃ (Fin (size a + 1) → Bool))
    (hδ : 0 ≤ δ) (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖A * HamiltonianEvolution (offset ρ) δ - 1‖ ≤ ‖A-1‖ + δ/2 := by
  have hh : (offset ρ).IsHermitian := data_hermitian _
  have he := hamiltonianEvolution_unitary hh δ
  have h : A * HamiltonianEvolution (offset ρ) δ - 1 =
      (A-1)*HamiltonianEvolution (offset ρ) δ + (HamiltonianEvolution (offset ρ) δ - 1) := by
    rw [sub_mul,one_mul,sub_add_sub_cancel]
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (CStarRing.norm_mul_mem_unitary _ he).le
  refine (identity_distance hh hδ).trans ?_
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (offset_bound ρ) hδ

/-- A full operator estimate on the actual circuit, including all the noncentral labels. -/
theorem loss (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 0 < a)
    (hδ : 0 < δ) (hr : (a:ℝ)^3*δ ≤ 1) :
    ‖productStep δ (labelledLayers (term ρ) (groups a)) - 1‖ ≤ δ-(a:ℝ)^6/64*δ^3 := by
  have hu : ((a^3:ℕ):ℝ)*(δ/2) ≤ 1 := by push_cast; linarith only [hr]
  have he := echo_loss (by positivity : 0 < δ/2) hu
  rw [Nat.cast_pow] at he
  rw [step_eq ρ ha]
  refine (offset_cost ρ hδ.le _).trans ?_
  rw [← map_one (OneSite.place ρ 0),← map_sub]
  refine (add_le_add_left ((OneSite.bound ρ 0 _).trans he) _).trans ?_
  exact le_of_eq (by ring)

/-- The same estimate implies that the step is in a small neighbourhood of identity. -/
theorem small (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 0 < a)
    (hδ : 0 < δ) (hr : (a:ℝ)^3*δ ≤ 1) :
    ‖productStep δ (labelledLayers (term ρ) (groups a)) - 1‖ ≤ δ :=
  (loss ρ ha hδ hr).trans (sub_le_self _ (by positivity))

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
