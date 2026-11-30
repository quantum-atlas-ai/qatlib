/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpectralMeas17.NativeWalk

/-!
# Endpoint modes of the LCU spectral walk

[PoulinEtAl2018], [fixed preprint](https://arxiv.org/pdf/1711.11025v3),
Eqs. (5)–(7), describe the two-dimensional walk for interior energies.
At unit squared energy, the unscaled SELECT residual has squared norm
zero. The embedded signal itself is the walk eigenstate.
-/

@[expose] public section

noncomputable section
open Matrix
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Foundations.MatrixGeometry.LcuFrame
open Qatlib.Papers.SpectralMeas17.PauliExpect
open Qatlib.Papers.SpectralMeas17.NativeWalk

namespace Qatlib.Papers.SpectralMeas17

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- At squared energy one, a normalized signal is already an eigenstate of the walk. -/
theorem walk_signal_endpoint (β : J → ℝ) (P : J → Matrix I I ℂ) (φ : State I) (E : ℝ)
    (hβ : ∑ j, β j ^ 2 = 1) (hφ : Normalized φ)
    (hPH : ∀ j, (P j)ᴴ = P j) (hP2 : ∀ j, P j * P j = 1)
    (heig : ham β P *ᵥ φ = (E : ℂ) • φ) (hE : E ^ 2 = 1) :
    walk β P *ᵥ phi0 β φ = (E : ℂ) • phi0 β φ := by
  have h00 : Inner (phi0 β φ) (phi0 β φ) = 1 :=
    (normalized_iff_inner _).1 (phi0_normalized β φ hβ hφ)
  have h01 : Inner (phi0 β φ) (Vphi0 β P φ) = (E : ℂ) := by
    rw [← embedding_mulVec, inner_mulVec_left_rect, embedding_adjoint_Vphi0, heig,
      inner_smul_right', (normalized_iff_inner _).1 hφ, mul_one]
  have h10 : Inner (Vphi0 β P φ) (phi0 β φ) = (E : ℂ) := by
    rw [← inner_conj_symm', h01, star_ofReal']
  have h11 : Inner (Vphi0 β P φ) (Vphi0 β P φ) = 1 := by
    rw [← select_phi0, inner_mulVec_left_rect, select_adjoint P hPH,
      Matrix.mulVec_mulVec, select_square P hP2, Matrix.one_mulVec, h00]
  have hEc : (E : ℂ) ^ 2 = 1 := by exact_mod_cast hE
  let r := Vphi0 β P φ - (E : ℂ) • phi0 β φ
  have hr : Inner r r = 0 := by
    dsimp only [r]
    rw [inner_sub_left', inner_sub_right', inner_sub_right', inner_smul_left', inner_smul_left',
      inner_smul_right', inner_smul_right', star_ofReal', h00, h01, h10, h11]
    simp only [mul_one, ← pow_two, hEc, sub_self]
  have hrHilbert : toHilbert r = 0 :=
    inner_self_eq_zero.mp ((inner_toHilbert r r).trans hr)
  have hrZero : r = 0 := by
    funext x
    have hx := congrArg (fun u : EuclideanSpace ℂ (J × I) => WithLp.ofLp u x) hrHilbert
    simpa only [toHilbert, WithLp.ofLp_toLp, Pi.zero_apply] using! hx
  have hSelect : Vphi0 β P φ = (E : ℂ) • phi0 β φ := sub_eq_zero.mp hrZero
  rw [walk, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, select_phi0, hSelect,
    Matrix.mulVec_smul, reflection_phi0 β φ hβ]
  simp

/-- The signed-Pauli walk has a unit signal mode with eigenvalue `E` at either endpoint. -/
theorem native_walk_endpoint {n : ℕ} (α : J → ℝ) (words : J → PauliWord n)
    (φ : State (Fin n → Bool)) (E : ℝ) (hα : 0 < coefficientScale α) (hφ : Normalized φ)
    (heig : normalizedHamiltonian α words *ᵥ φ = (E : ℂ) • φ) (hE : E ^ 2 = 1) :
    ‖toHilbert (frame (n := n) α *ᵥ φ)‖ = 1 ∧
      operator α words *ᵥ (frame (n := n) α *ᵥ φ) =
        (E : ℂ) • (frame (n := n) α *ᵥ φ) := by
  have hβ := coefficientAmplitude_normalized α hα
  rw [frame, embedding_mulVec]
  refine ⟨(normalized_iff_hilbert _).1 (phi0_normalized _ φ hβ hφ), ?_⟩
  have he : ham (coefficientAmplitude α) (terms α words) *ᵥ φ = (E : ℂ) • φ := by
    rwa [computed_hamiltonian α words hα]
  exact walk_signal_endpoint _ _ _ _ hβ hφ (fun j => signedTerm_adjoint _ _)
    (fun j => signedTerm_square _ _) he hE

end Qatlib.Papers.SpectralMeas17
