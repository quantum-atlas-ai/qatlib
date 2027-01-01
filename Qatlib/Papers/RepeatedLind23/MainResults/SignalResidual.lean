/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalChannel

@[expose] public section

/-!
# The orthogonal residual of Eq. (42)

The missing factor of the orthogonal component is determined by the
input. For a normalized block that is already unitary, the component
vanishes on the entire input space.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.PureStateMath (Ket)

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- Operator form of the orthogonal decomposition and its norm balance. -/
theorem residual {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (h : ProjectedUnitaryEncoding A U F F) :
    let R := U * F - F * A
    U * F = F * A + R ∧ Fᴴ * R = 0 ∧ Rᴴ * R = 1 - Aᴴ * A := by
  intro R
  have he : Fᴴ * (U * F) = A := by rw [← Matrix.mul_assoc]; exact h.encoded
  have hi : Fᴴ * F = 1 := h.left_isometry
  have ho : Fᴴ * R = 0 := by
    unfold R
    rw [Matrix.mul_sub,he,← Matrix.mul_assoc,hi,Matrix.one_mul,sub_self]
  have hu : (U * F)ᴴ * (U * F) = 1 :=
    IsIsometry.mul (unitary_iso h.unitary) h.right_isometry
  have hw : Rᴴ * F = 0 := by
    have hh := congrArg Matrix.conjTranspose ho
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using hh
  have hd : U * F = F * A + R := by unfold R; abel
  refine ⟨hd,ho,?_⟩
  rw [hd,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_add,Matrix.mul_assoc Aᴴ Fᴴ,← Matrix.mul_assoc Fᴴ F,hi,Matrix.one_mul,
    Matrix.mul_assoc Aᴴ Fᴴ R,ho,Matrix.mul_zero,← Matrix.mul_assoc Rᴴ,hw,
    Matrix.zero_mul,add_zero,zero_add] at hu
  exact eq_sub_of_add_eq' hu

theorem exact_block {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (h : ProjectedUnitaryEncoding A U F F) (ha : A ∈ Matrix.unitaryGroup _ ℂ) :
    U * F - F * A = 0 := by
  refine Matrix.conjTranspose_mul_self_eq_zero.mp ?_
  exact (residual h).2.2.trans (sub_eq_zero.mpr (show Aᴴ * A = 1 from unitary_iso ha).symm)

/-- A single nonzero label gives an actual coefficient-encoded instance
with zero residual. -/
theorem one_label {V : Matrix I I ℂ} (hv : V ∈ Matrix.unitaryGroup _ ℂ) :
    let z : Fin 1 := 0
    let U := coefficientLCUUnitary (fun _ => 1) (fun _ => V) z
    let F := prepareLift (I := I) (Ket z)
    U * F - F * V = 0 := by
  have h := coefficientLCUUnitary_projectedEncoding (fun _ : Fin 1 => 1)
    (fun _ => V) 0 (by simp [coefficientMass]) (fun _ => hv)
  simp only [Fin.sum_univ_one,coefficientMass,norm_one,Complex.ofReal_one,div_one,one_smul] at h
  exact exact_block h hv

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
