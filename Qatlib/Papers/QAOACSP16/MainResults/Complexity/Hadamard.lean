/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Control
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical one-wire Hadamard for preparing the input

The computational basis uses false for zero. With this convention
the standard matrix is the normalized sum X+Z, regardless of which
sign convention is subsequently used by a cost function.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V : Type} [Fintype V] [DecidableEq V] (v : V)

/-- The two Pauli generators implementing the Hadamard. -/
def hadamard := ((Real.sqrt 2 : ℂ)⁻¹) • (bitX v + bitZ v)

private theorem z_square : bitZ v * bitZ v = 1 := by
  rw [bitZ,Matrix.diagonal_mul_diagonal]
  ext x y
  rw [Matrix.diagonal_apply,Matrix.one_apply]
  by_cases h : x = y
  · subst y
    cases x v <;> simp [Hyper.spin]
  · simp [h]

private theorem anticomm : bitX v * bitZ v = -(bitZ v * bitX v) := by
  ext x y
  rw [bitZ,Matrix.mul_diagonal,Matrix.neg_apply,Matrix.diagonal_mul,bitX,Matrix.of_apply]
  split
  · next h =>
    subst y
    cases hv : x v <;> simp [toggle,Hyper.spin,hv]
  · simp

/-- Unitarity of the physical wire gate. -/
theorem hadamard_unitary : hadamard v ∈ unitaryGroup (V → Bool) ℂ := by
  have hh : (hadamard v)ᴴ = hadamard v := by
    simp [hadamard,Matrix.conjTranspose_smul,bitX_hermitian,bitZ_hermitian]
  have he : ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : (bitX v + bitZ v) * (bitX v + bitZ v) = 1 + 1 := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,bitX_sq,z_square,anticomm]
    abel
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,hh,hadamard,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,hs]
  ext x y
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

/-- The gate acts only on the specified qubit. -/
theorem hadamard_local : ActsOn {v} (hadamard v) := by
  intro i hi
  have hx := ActsOn.on_x (Finset.mem_singleton_self v) i hi
  have hz := ActsOn.on_z (Finset.mem_singleton_self v) i hi
  exact ⟨(hx.1.add_right hz.1).smul_right _,(hx.2.add_right hz.2).smul_right _⟩

/-- Component formula for the action of H. -/
theorem hadamard_apply (ψ : (V → Bool) → ℂ) (x : V → Bool) :
    (hadamard v *ᵥ ψ) x = (Real.sqrt 2 : ℂ)⁻¹ *
      (ψ (toggle v x) + (Hyper.spin (x v) : ℂ) * ψ x) := by
  rw [hadamard,Matrix.smul_mulVec,Matrix.add_mulVec,Pi.smul_apply,
    Pi.add_apply,bitZ,Matrix.mulVec_diagonal]
  simp [mulVec,dotProduct,bitX]

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates
