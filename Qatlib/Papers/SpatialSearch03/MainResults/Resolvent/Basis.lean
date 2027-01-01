/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral coordinates of the physical search Hamiltonian

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_eigenvector spectral_weights_sum)

variable (γ : ℝ) (w : V n d)

/-- All energies, with multiplicities, of the oracle-perturbed Hamiltonian. -/
def level : V n d → ℝ := (H_hermitian γ w).eigenvalues

/-- Full change of basis, including states at energy poles. -/
def basis : Matrix (V n d) (V n d) ℂ := (H_hermitian γ w).eigenvectorUnitary

def state (i : V n d) : QState (V n d) := fun x => basis γ w x i

theorem basis_unitary : basis γ w ∈ Matrix.unitaryGroup (V n d) ℂ :=
  (H_hermitian γ w).eigenvectorUnitary.property

theorem basis_eigen (i : V n d) :
    H γ w *ᵥ state γ w i = (level γ w i : ℂ) • state γ w i := by
  have h := (H_hermitian γ w).mulVec_eigenvectorBasis i
  rw [← Complex.coe_smul] at h
  exact h

theorem state_normalized (i : V n d) : Normalized (state γ w i) := by
  rw [normalized_iff_inner_self]
  have h : (basis γ w)ᴴ * basis γ w = 1 := mem_unitaryGroup_iff'.mp (basis_unitary γ w)
  have hi := congrArg (fun B : Matrix (V n d) (V n d) ℂ => B i i) h
  change ((basis γ w)ᴴ * basis γ w) i i = (1 : Matrix (V n d) (V n d) ℂ) i i at hi
  rw [Matrix.one_apply_eq] at hi
  exact hi

theorem state_parseval (ψ : QState (V n d)) (h : Normalized ψ) :
    ∑ i, ‖Inner (state γ w i) ψ‖ ^ 2 = 1 :=
  spectral_weights_sum (basis γ w) ψ (basis_unitary γ w) h

theorem reconstruct (ψ : QState (V n d)) :
    basis γ w *ᵥ ((basis γ w)ᴴ *ᵥ ψ) = ψ := by
  rw [mulVec_mulVec,show basis γ w * (basis γ w)ᴴ = 1 from
    mem_unitaryGroup_iff.mp (basis_unitary γ w),one_mulVec]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
