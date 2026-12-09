/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.DirectBoundary
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Two-flag postselection for the direct boundary

The direct circuit of [StreamlineTDA22], Appendix C.2.2, Eq. (51)
applies a reversible source-membership flag, the normalized Majorana
unitary, and a reversible target-membership flag. Keeping both flags
zero selects the two membership projectors and the vertex-deletion
corner.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FermionAlgebra.CarJordanWigner
open scoped BigOperators Kronecker

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- Toggle the first flag when the input label fails the source membership test. -/
def flagInput {n : ℕ} (k : ℕ) (mem : Reg n → Bool)
    (z : Reg n × (Bool × Bool)) : Reg n × (Bool × Bool) :=
  if directWeight z.1 = k ∧ mem z.1 then z else (z.1, (!z.2.1, z.2.2))

/-- Toggle the second flag when the output label fails the target membership test. -/
def flagOutput {n : ℕ} (k : ℕ) (mem : Reg n → Bool)
    (z : Reg n × (Bool × Bool)) : Reg n × (Bool × Bool) :=
  if directWeight z.1 = k ∧ mem z.1 then z else (z.1, (z.2.1, !z.2.2))

private theorem flag_input_inv {n : ℕ} (k : ℕ) (mem : Reg n → Bool) :
    Function.Involutive (flagInput k mem) := by
  intro z
  by_cases hz : directWeight z.1 = k ∧ mem z.1 <;> simp [flagInput, hz]

private theorem flag_output_inv {n : ℕ} (k : ℕ) (mem : Reg n → Bool) :
    Function.Involutive (flagOutput k mem) := by
  intro z
  by_cases hz : directWeight z.1 = k ∧ mem z.1 <;> simp [flagOutput, hz]

private theorem perm_sandwich {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) {f g : I → I} (hf : Function.Involutive f) (i j : I) :
    (permMatrix f * U * permMatrix g) i j = U (f i) (g j) := by
  have hright (a : I) : (U * permMatrix g) a j = U a (g j) := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (g j)]
    · simp [permMatrix]
    · intro b hb
      simp [permMatrix, hb]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_eq_single (f i)]
  · rw [hright]
    simp [permMatrix, hf i]
  · intro a ha
    have h : i ≠ f a := fun h => ha (by rw [h, hf a])
    simp [permMatrix, h]

/-- A direct boundary word, applying the two flags before and after the
normalized data operation. -/
noncomputable def directBoundaryWord {n : ℕ} (k : ℕ) (src dst : Reg n → Bool) :
    Matrix (Reg n × (Bool × Bool)) (Reg n × (Bool × Bool)) ℂ :=
  permMatrix (flagOutput k dst) *
    ((((Real.sqrt (n : ℝ) : ℂ)⁻¹) • boundaryMajorana n) ⊗ₖ
      (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) *
    permMatrix (flagInput (k + 1) src)

/-- The two-flag word is unitary for a nonempty vertex register. -/
theorem direct_word_unitary {n : ℕ} (hn : 0 < n) (k : ℕ) (src dst : Reg n → Bool) :
    directBoundaryWord k src dst ∈ Matrix.unitaryGroup (Reg n × (Bool × Bool)) ℂ := by
  let U := ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • boundaryMajorana n
  have hu : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp (boundary_unitary hn))
  have ht : (U ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ∈
      Matrix.unitaryGroup (Reg n × (Bool × Bool)) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one]
  exact mul_mem (mul_mem (permMatrix_unitary (flag_output_inv k dst)) ht)
    (permMatrix_unitary (flag_input_inv (k + 1) src))

/-- Postselection at both zero flags yields the restricted boundary divided
by the square root of the vertex count, as in [StreamlineTDA22], Eq. (51). -/
theorem direct_word_corner {n : ℕ} (k : ℕ) (src dst : Reg n → Bool) :
    (fun y x => directBoundaryWord k src dst (y, (false, false)) (x, (false, false))) =
      ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
        (directCut k dst * (∑ i : Fin n, annihilation i) * directCut (k + 1) src) := by
  rw [← boundary_cut src dst]
  funext y x
  unfold directBoundaryWord
  rw [perm_sandwich _ (flag_output_inv k dst)]
  by_cases hy : directWeight y = k ∧ dst y <;>
    by_cases hx : directWeight x = k + 1 ∧ src x <;>
    simp [flagOutput, flagInput, hy, hx, directCut, Matrix.diagonal_mul, Matrix.mul_diagonal]

end Qatlib.Papers.StreamlineTDA22.MainResults
