/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Meter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact energy phases of the digital pointer

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We realize the proposed measurements in section V with the digital pointer of
[arXiv:quant-ph/0204013](https://arxiv.org/abs/quant-ph/0204013), equations (5) through (11).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Pointer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate Kronecker

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_conjTranspose hamiltonianEvolution_eigenvector
    spectral_weights_sum rankOneProjector rankOneProjector_mulVec)

/-- The z-th column of joint amplitudes. -/
def column {ι : Type} (v : QState (ι × Bool)) (z : Bool) : QState ι :=
  fun x => v (x,z)

/-- Tensoring a test vector with a pointer basis ket reads the
specified column of the joint state. -/
theorem inner_column {ι : Type} [Fintype ι] (v : QState (ι × Bool))
    (u : QState ι) (z : Bool) :
    Inner (TensorState u (Ket z)) v = Inner u (column v z) := by
  cases z <;> simp [Qatlib.Foundations.PureStateMath.Inner,dotProduct,Fintype.sum_prod_type,column,
    Qatlib.Foundations.PureStateMath.Ket]

/-- Unitary evolution by the coupled Hamiltonian throughout the
physical interaction time τ. -/
def pulse (γ : ℝ) (w : V n d) (τ : ℝ) := HamiltonianEvolution (interaction γ w) τ

/-- The joint operation neither discards a branch nor requires
postselection. -/
theorem pulse_unitary (γ : ℝ) (w : V n d) (τ : ℝ) :
    pulse γ w τ ∈ unitaryGroup (V n d × Bool) ℂ :=
  hamiltonianEvolution_unitary (interaction_hermitian γ w) τ

/-- Equation (10) of the measurement protocol, specialized to the
lattice and one ancillary qubit. -/
theorem pulse_eigen (γ : ℝ) (w i : V n d) (z : Bool) (τ : ℝ) :
    pulse γ w τ *ᵥ TensorState (state γ w i) (Ket z) =
      phase (level γ w i * momentum z) τ • TensorState (state γ w i) (Ket z) :=
  hamiltonianEvolution_eigenvector _ _ _ _ (joint_eigen γ w i z)

/-- The same phase formula for arbitrary incoming joint amplitudes. -/
theorem pulse_column (γ : ℝ) (w i : V n d) (z : Bool) (τ : ℝ)
    (v : QState (V n d × Bool)) :
    Inner (state γ w i) (column (pulse γ w τ *ᵥ v) z) =
      phase (level γ w i * momentum z) τ * Inner (state γ w i) (column v z) := by
  rw [← inner_column,← inner_column,inner_mulVec_adjoint,pulse,
    hamiltonianEvolution_conjTranspose _ (interaction_hermitian γ w),
    hamiltonianEvolution_eigenvector _ _ _ _ (joint_eigen γ w i z),inner_smul_left_state,
    ← phase,phase_adjoint]

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
