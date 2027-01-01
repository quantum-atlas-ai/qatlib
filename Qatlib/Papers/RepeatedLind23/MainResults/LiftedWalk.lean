/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalFlag

@[expose] public section

/-!
# Hermitian part of the lifted walk

The Hermitian part acts on the entire embedded input as the original
normalized Hamiltonian. This statement also covers boundary eigenvalues
and makes no assumption about invariant planes of the supplied SELECT.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open Qatlib.Foundations.PureStateMath.Reflection

/-- The Hermitian part of a square matrix. -/
def part (W : Matrix H H ℂ) := (2 : ℂ)⁻¹ • (W + Wᴴ)

/-- The unitary step using the positive sign for reflection on the signal range. -/
def reflected (V : Matrix H H ℂ) (F : Matrix H I ℂ) :=
  ReflectionAbout (rangeProjector F) * V

/-- The signal frame is fixed by its range reflection. -/
theorem reflected_frame {F : Matrix H I ℂ} (hf : IsIsometry F) :
    ReflectionAbout (rangeProjector F) * F = F := by
  rw [ReflectionAbout,rangeProjector,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_assoc,show Fᴴ * F = 1 from hf,Matrix.mul_one,Matrix.one_mul,two_smul]
  abel

/-- A Hermitian unitary encoding yields an exact intertwiner for the Hermitian
part of its reflected walk. -/
theorem part_reflected {A : Matrix I I ℂ} {V : Matrix H H ℂ} {F : Matrix H I ℂ}
    (h : ProjectedUnitaryEncoding A V F F) (hv : Vᴴ = V) :
    part (reflected V F) * F = F * A := by
  have hp := rangeProjector_isOrthogonalProjector h.left_isometry
  have hc : (rangeProjector F * V) * F = F * A := by
    rw [← h.encoded]
    simp only [compress,rangeProjector,Matrix.mul_assoc]
  rw [part,reflected,Matrix.conjTranspose_mul,hv,reflectionAbout_conjTranspose hp,
    Matrix.smul_mul,Matrix.add_mul,Matrix.mul_assoc V,reflected_frame h.left_isometry,
    ReflectionAbout,Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    hc,Matrix.one_mul,sub_add_cancel,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- The two registers below the polynomial control bit. -/
abbrev Payload (H : Type) := Bool × Bool × H

/-- Lift arbitrary block encodings using a controlled unitary and its adjoint. -/
def lifted (U : Matrix H H ℂ) (F : Matrix H I ℂ) : Matrix (Payload H) (Payload H) ℂ :=
  reflected (flag (parallelOracle (J := Bool) U)) (hamiltonianFrame F)

/-- The lifted walk is unitary and its Hermitian part exactly transports the
normalized Hamiltonian through the initialized frame. -/
theorem lifted_spec {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (ha : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F) :
    lifted U F ∈ Matrix.unitaryGroup _ ℂ ∧
    IsIsometry (hamiltonianFrame F) ∧
    part (lifted U F) * hamiltonianFrame F = hamiltonianFrame F * A := by
  have hf := flag_encoding ha (parallel_encoding h)
  exact ⟨mul_mem (reflectionAbout_unitary
    (rangeProjector_isOrthogonalProjector hf.left_isometry)) hf.unitary,
    hf.left_isometry,part_reflected hf (flag_hermitian _)⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
