/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Evolved
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Information.States.PureStateMath.PolymorphicPartialTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One ancillary qubit for a lattice energy measurement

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

/-- The two momentum eigenvalues in the one-bit digital pointer. -/
def momentum (z : Bool) : ℝ := if z then 1/2 else 0

/-- A computational basis pointer has definite momentum. -/
def meter : Matrix Bool Bool ℂ := diagonal fun z => (momentum z:ℂ)

/-- Hermiticity of the pointer momentum. -/
theorem meter_hermitian : meter.IsHermitian := by
  apply isHermitian_diagonal_iff.mpr
  intro z
  simp [IsSelfAdjoint]

/-- The two pointer eigenvalues are zero and one half. -/
theorem meter_ket (z : Bool) : meter *ᵥ Ket z = (momentum z:ℂ) • Ket z := by
  funext b
  cases b <;> cases z <;>
    simp [meter,mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- The measurement coupling is the full marked spatial Hamiltonian
tensored with the pointer momentum. -/
def interaction (γ : ℝ) (w : V n d) := TensorGate (H γ w) meter

/-- This is a Hermitian operator on the enlarged space. -/
theorem interaction_hermitian (γ : ℝ) (w : V n d) : (interaction γ w).IsHermitian := by
  change (TensorGate (H γ w) meter)ᴴ = _
  rw [tensorGate_conjTranspose,(H_hermitian γ w).eq,meter_hermitian.eq]
  rfl

/-- A single qubit doubles the register dimension. -/
theorem joint_card (n d : ℕ) [NeZero n] :
    Fintype.card (V n d × Bool) = 2*n^d := by
  rw [Fintype.card_prod,volume,Fintype.card_bool,mul_comm]

/-- Each product of an energy state and a pointer momentum state
diagonalizes the actual interaction. -/
theorem joint_eigen (γ : ℝ) (w i : V n d) (z : Bool) :
    interaction γ w *ᵥ TensorState (state γ w i) (Ket z) =
      ((level γ w i * momentum z:ℝ):ℂ) • TensorState (state γ w i) (Ket z) := by
  have hx := applyGate_tensorGate (H γ w) meter (state γ w i) (Ket z)
  unfold ApplyGate at hx
  rw [interaction,hx,basis_eigen,meter_ket]
  funext x
  simp only [TensorState,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
