/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.Torsion.Free

@[expose] public section

/-!
# One-step mixing for the simple reflecting agent

Appendix V.E.2 of [PaparoEtAl2014] uses a column-constant Markov matrix
to encode the action distribution for each percept. The matrix has rank one,
has no nonzero eigenvalue other than one, and exactly recovers its prescribed
stationary distribution after a single transition.

<https://arxiv.org/pdf/1401.4997v2#page=13>
-/

namespace Qatlib.Papers.QActiveLearn14.ClassicalAgent

open Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {I : Type*} [Fintype I]

/-- The column-constant transition matrix from the simple reflecting-agent model. -/
noncomputable def reflectingKernel (π : I → ℝ) : Matrix I I ℝ :=
  Matrix.vecMulVec π 1

/-- Each entry is nonnegative and every column has total mass one for a probability law. -/
theorem reflectingKernel_stochastic (π : I → ℝ)
    (h₀ : ∀ i, 0 ≤ π i) (h₁ : ∑ i, π i = 1) :
    (∀ i j, 0 ≤ reflectingKernel π i j) ∧
      (∀ j, ∑ i, reflectingKernel π i j = 1) := by
  constructor
  · intro i j
    simpa [reflectingKernel, Matrix.vecMulVec_apply] using h₀ i
  · intro j
    simpa [reflectingKernel, Matrix.vecMulVec_apply] using h₁

/-- The transition map sends a vector to its total mass times the prescribed column. -/
theorem reflectingKernel_mulVec (π v : I → ℝ) :
    reflectingKernel π *ᵥ v = (∑ i, v i) • π := by
  rw [reflectingKernel, Matrix.vecMulVec_mulVec, one_dotProduct]
  funext i
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  exact mul_comm _ _

/-- Every normalized starting vector is mapped to `π` in one step.
In particular the normalized stationary vector is unique. -/
theorem reflectingKernel_one_step (π v : I → ℝ) (hv : ∑ i, v i = 1) :
    reflectingKernel π *ᵥ v = π := by
  rw [reflectingKernel_mulVec, hv, one_smul]

/-- The normalized stationary distribution is fixed by the reflecting kernel. -/
theorem reflectingKernel_stationary (π : I → ℝ) (hπ : ∑ i, π i = 1) :
    reflectingKernel π *ᵥ π = π :=
  reflectingKernel_one_step π π hπ

/-- The reflecting kernel is exactly rank one when the column has unit mass. -/
theorem reflectingKernel_rank_one [Nonempty I] (π : I → ℝ) (hπ : ∑ i, π i = 1) :
    (reflectingKernel π).rank = 1 := by
  have hnonzero : π ≠ 0 := by
    intro he
    rw [he] at hπ
    simp at hπ
  have hcol (j : I) : (reflectingKernel π).col j = π := by
    funext i
    simp [Matrix.col_apply, reflectingKernel]
  have hrange : Set.range (reflectingKernel π).col = {π} := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact Set.mem_singleton_iff.mpr (hcol j)
    · intro hv
      rcases ‹Nonempty I› with ⟨j⟩
      exact ⟨j, (hcol j).trans (Set.mem_singleton_iff.mp hv).symm⟩
  rw [Matrix.rank_eq_finrank_span_cols, hrange]
  exact finrank_span_singleton hnonzero

/-- Only zero and one can be eigenvalues of the reflecting kernel. -/
theorem reflectingKernel_eigenvalue (π v : I → ℝ) (hπ : ∑ i, π i = 1)
    (hv : v ≠ 0) (value : ℝ) (h : reflectingKernel π *ᵥ v = value • v) :
    value = 0 ∨ value = 1 := by
  by_cases hvalue : value = 0
  · exact Or.inl hvalue
  · right
    rw [reflectingKernel_mulVec] at h
    have hvsum : (∑ i, v i) ≠ 0 := by
      intro hzero
      rw [hzero, zero_smul] at h
      exact hv ((smul_eq_zero.mp h.symm).resolve_left hvalue)
    have heq := congrArg (fun w : I → ℝ => ∑ i, w i) h
    have hsum : (∑ i, v i) = value * (∑ i, v i) := by
      simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ, mul_one] using heq
    have hz : (value - 1) * (∑ i, v i) = 0 := by rw [sub_mul, one_mul, ← hsum, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hvsum)

/-- Two distinct actions give a nonzero, zero-mass eigenvector with eigenvalue zero. -/
theorem reflectingKernel_zero_eigenvector [DecidableEq I] (π : I → ℝ)
    (i j : I) (hij : i ≠ j) :
    let v := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
    v ≠ 0 ∧ reflectingKernel π *ᵥ v = 0 := by
  dsimp only
  constructor
  · intro h
    have hi := congrFun h i
    simp [Pi.sub_apply, Pi.single_eq_of_ne hij] at hi
  · rw [reflectingKernel_mulVec]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Fintype.sum_pi_single', sub_self, zero_smul]

/-- With at least two distinct actions, the normalized reflecting kernel has rank one,
mixes in one step, and has exactly the real eigenvalues zero and one. -/
theorem reflecting_kernel_one_step_mixing [DecidableEq I] (π : I → ℝ)
    (hπ : ∑ i, π i = 1) (i j : I) (hij : i ≠ j) :
    (reflectingKernel π).rank = 1 ∧
      (∀ v, (∑ a, v a) = 1 → reflectingKernel π *ᵥ v = π) ∧
      (∀ (v : I → ℝ) (value : ℝ), v ≠ 0 → reflectingKernel π *ᵥ v = value • v →
        value = 0 ∨ value = 1) ∧
      (∃ v : I → ℝ, v ≠ 0 ∧ reflectingKernel π *ᵥ v = 0) := by
  let : Nonempty I := ⟨i⟩
  exact ⟨reflectingKernel_rank_one π hπ, fun v => reflectingKernel_one_step π v,
    fun v value hv => reflectingKernel_eigenvalue π v hπ hv value,
    _, reflectingKernel_zero_eigenvector π i j hij⟩

end Qatlib.Papers.QActiveLearn14.ClassicalAgent
