/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Conditional walk evolution in the two pointer branches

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

/-- Equality of every spectral coordinate determines the state,
including in degenerate eigenspaces. -/
theorem spectral_ext (γ : ℝ) (w : V n d) {v u : QState (V n d)}
    (h : ∀ i, Inner (state γ w i) v = Inner (state γ w i) u) : v = u := by
  have he : (basis γ w)ᴴ *ᵥ v = (basis γ w)ᴴ *ᵥ u := funext h
  calc
    v = _ := (reconstruct γ w v).symm
    _ = _ := by rw [he,reconstruct]

/-- The spatial propagator acts by a phase in this basis for any input. -/
theorem system_component (γ : ℝ) (w i : V n d) (t : ℝ) (v : QState (V n d)) :
    Inner (state γ w i) (HamiltonianEvolution (H γ w) t *ᵥ v) =
      phase (level γ w i) t * Inner (state γ w i) v := by
  rw [inner_mulVec_adjoint,hamiltonianEvolution_conjTranspose _ (H_hermitian γ w),
    hamiltonianEvolution_eigenvector _ _ _ _ (basis_eigen γ w i),inner_smul_left_state,
    ← phase,phase_adjoint]

/-- Pointwise reduction of the physical pulse to a controlled walk.
The duration is multiplied by the momentum of the relevant branch. -/
theorem branch (γ : ℝ) (w : V n d) (τ : ℝ) (v : QState (V n d × Bool)) (z : Bool) :
    column (pulse γ w τ *ᵥ v) z =
      HamiltonianEvolution (H γ w) (τ*momentum z) *ᵥ column v z := by
  apply spectral_ext γ w
  intro i
  rw [pulse_column,system_component]
  have he : phase (level γ w i * momentum z) τ = phase (level γ w i) (τ * momentum z) := by
    simp only [phase,Complex.ofReal_mul]
    congr 1
    ring
  rw [he]

/-- Joint output from the ready pointer, uniformly superposed in its
two momentum states. -/
def coupled (γ : ℝ) (w : V n d) (τ : ℝ) (v : QState (V n d)) :=
  pulse γ w τ *ᵥ TensorState v (Uniform Bool)

/-- Normalization of the interacting system for every incoming pure state. -/
theorem coupled_normalized (γ : ℝ) (w : V n d) (τ : ℝ) {v : QState (V n d)}
    (hv : Normalized v) : Normalized (coupled γ w τ v) :=
  normalized_applyGate (pulse_unitary γ w τ)
    (normalized_tensorState hv (normalized_uniform (by decide)))

/-- In either arm the amplitude contains exactly the initial pointer factor. -/
theorem coupled_column (γ : ℝ) (w : V n d) (τ : ℝ) (v : QState (V n d)) (z : Bool) :
    column (coupled γ w τ v) z =
      Uniform Bool z • (HamiltonianEvolution (H γ w) (τ*momentum z) *ᵥ v) := by
  have hh : column (TensorState v (Uniform Bool)) z = Uniform Bool z • v := by
    funext x
    exact mul_comm _ _
  rw [coupled,branch,hh,mulVec_smul]

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
