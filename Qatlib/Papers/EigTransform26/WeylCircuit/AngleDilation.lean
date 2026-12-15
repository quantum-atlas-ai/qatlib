/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.HermitianLift
public import Qatlib.Concepts.Operator.Norms.PhaseGeometry.Phase
public import Qatlib.Papers.PauliPrecond26.DirectEncoding.SourceDirectEncoding

@[expose] public section

/-!
# Angle-dependent Hermitian signal dilation

The block lift and plus-state reduction implement Equations (4.20), (4.22), and (4.24)
of [the fixed preprint](https://arxiv.org/pdf/2607.25812v1).
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.MatrixAlgebra.HermitianLift
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Papers.PauliPrecond26.DirectEncoding

namespace Qatlib.Papers.EigTransform26.WeylCircuit

/-- Giving an actual encoded unitary a real scalar phase and lifting it gives a Hermitian
involution. Its plus-state and clean-frame compression is the Hermitian part of the phased
encoded signal. -/
theorem angle_signal_dilation {M I : Type*} [Fintype M] [DecidableEq M]
    (U : Matrix M M ℂ) (hU : U ∈ Matrix.unitaryGroup M ℂ)
    (F : Matrix M I ℂ) (θ : ℝ) :
    let B := anglePhase (-θ) • U
    let V := lift B
    Vᴴ = V ∧ V * V = 1 ∧
      Fᴴ * ancillaPlusReduce V * F =
        (2 : ℂ)⁻¹ • ((Fᴴ * B * F) + (Fᴴ * B * F)ᴴ) := by
  dsimp only
  let z := anglePhase (-θ)
  let B := z • U
  change (lift B)ᴴ = lift B ∧ lift B * lift B = 1 ∧
      Fᴴ * ancillaPlusReduce (lift B) * F =
        (2 : ℂ)⁻¹ • ((Fᴴ * B * F) + (Fᴴ * B * F)ᴴ)
  have hz : star z * z = 1 := anglePhase_isPhase (-θ)
  have hleft : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hright : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  have bleft : Bᴴ * B = 1 := by
    simp [B, Matrix.conjTranspose_smul, smul_smul, hleft]
    change (z * star z) • (1 : Matrix M M ℂ) = 1
    rw [mul_comm z (star z), hz, one_smul]
  have bright : B * Bᴴ = 1 := by
    simp [B, Matrix.conjTranspose_smul, smul_smul, hright]
    change (star z * z) • (1 : Matrix M M ℂ) = 1
    rw [hz, one_smul]
  refine ⟨lift_adjoint B, lift_squared B bleft bright, ?_⟩
  rw [lift, ancillaPlusReduce_fromBlocks]
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]

end Qatlib.Papers.EigTransform26.WeylCircuit
