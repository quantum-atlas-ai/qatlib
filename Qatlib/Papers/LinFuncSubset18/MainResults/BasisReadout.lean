/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Measurement by changing to a subspace basis

The ideal measurement step of [LinFuncSubset18], §5.3 applies `U†`, where
the columns of `U` are a basis completing the distinguished subspace's
orthonormal basis. A computational-basis outcome belongs to the subspace
exactly when its index is in the distinguished set.
-/

set_option autoImplicit false

noncomputable section

open Matrix

namespace Qatlib.Papers.LinFuncSubset18.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The diagonal projection selecting the accepted computational-basis indices. -/
def basisMask (S : Finset I) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

/-- The selected projector in the original basis, given the chosen
orthonormal basis as the columns of a unitary. -/
def basisProjector (U : Matrix I I ℂ) (S : Finset I) : Matrix I I ℂ :=
  U * basisMask S * Uᴴ

/-- Express the unnormalized accepted branch in the measuring basis.
The matrix change of basis followed by measuring the selected indices is
the ideal `(W,W⊥)` measurement of §5.3. -/
theorem basis_readout (U : Matrix I I ℂ) (unitary : U ∈ Matrix.unitaryGroup I ℂ)
    (S : Finset I) (ψ : I → ℂ) (i : I) :
    (Uᴴ *ᵥ (basisProjector U S *ᵥ ψ)) i =
      if i ∈ S then (Uᴴ *ᵥ ψ) i else 0 := by
  have inv : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp unitary
  have prod : Uᴴ * basisProjector U S = basisMask S * Uᴴ := by
    rw [basisProjector, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, prod]
  have apply_diag (φ : I → ℂ) : (basisMask S *ᵥ φ) i = if i ∈ S then φ i else 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i]
    · by_cases hi : i ∈ S <;> simp [basisMask, hi]
    · intro j hj
      simp [basisMask, Matrix.diagonal, Ne.symm hj]
  exact ((congrFun (Matrix.mulVec_mulVec ψ (basisMask S) Uᴴ) i).symm).trans (apply_diag _)

end Qatlib.Papers.LinFuncSubset18.MainResults
