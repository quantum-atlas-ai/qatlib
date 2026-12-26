/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.Lcu.PrepareSelect

@[expose] public section

/-!
# Products of coherently selected matrices

Matrix multiplication acts independently on each branch, even when the
matrices on a branch do not commute. A branch of a controlled gate may
be the identity.
-/

set_option autoImplicit false
noncomputable section

open Matrix

namespace Qatlib.Concepts.BlockEncoding.LCU

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A product of two selections on the same register selects the ordered products. -/
theorem select_mul (U V : J → Matrix I I ℂ) :
    select U * select V = select (fun j => U j * V j) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [select, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro k _ h
    simp [Ne.symm h]
  simp

omit [Fintype I] [Fintype J] in
/-- Selecting the identity on every branch leaves both registers unchanged. -/
theorem select_one :
    select (fun _ : J => (1 : Matrix I I ℂ)) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [select, Matrix.one_apply, ite_and]

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- Selection respects adjoints on both registers. -/
theorem select_conjTranspose (U : J → Matrix I I ℂ) :
    (select U)ᴴ = select (fun j => (U j)ᴴ) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · simp [select, conjTranspose_apply, h]
  simp [select, conjTranspose_apply, h, Ne.symm h]

/-- Apply one matrix on label `a` and the identity on every other label. -/
def onLabel (a : J) (U : Matrix I I ℂ) : Matrix (J × I) (J × I) ℂ :=
  select (fun j => if j = a then U else 1)

omit [Fintype I] [Fintype J] in
/-- Controlling an identity has no effect. -/
theorem onLabel_one (a : J) : onLabel a (1 : Matrix I I ℂ) = 1 := by
  simp only [onLabel, ite_self, select_one]

omit [Fintype I] [Fintype J] in
/-- An adjoint is controlled by the same label as its forward gate. -/
theorem onLabel_conjTranspose (a : J) (U : Matrix I I ℂ) :
    (onLabel a U)ᴴ = onLabel a Uᴴ := by
  rw [onLabel, select_conjTranspose, onLabel]
  congr 1
  funext j
  split <;> simp

/-- Control an ordered product without changing its order. -/
theorem onLabel_mul (a : J) (U V : Matrix I I ℂ) :
    onLabel a U * onLabel a V = onLabel a (U * V) := by
  rw [onLabel, onLabel, select_mul, onLabel]
  congr 1
  funext j
  split <;> simp

/-- A single-label control preserves unitarity. -/
theorem onLabel_unitary (a : J) {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) :
    onLabel a U ∈ unitaryGroup (J × I) ℂ := by
  apply select_unitary
  intro j
  split
  · exact hU
  exact Submonoid.one_mem _

end Qatlib.Concepts.BlockEncoding.LCU
