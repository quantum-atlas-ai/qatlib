/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Single-shot randomized multi-product readout

Algorithm 1 and Eqs. (43)–(47) of arXiv:2101.07808 apply two sampled unitaries
conditioned on opposite states of one selector. Each copy of the system index
in the direct sum represents one value of that selector.
-/

@[expose] public section

namespace Qatlib.Papers.RandMPF21.SelectorReadout

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Operators on one finite-dimensional register. -/
abbrev System (ι : Type*) := Matrix ι ι ℂ

/-- Anti-controlled and controlled words, in matrix multiplication order. -/
noncomputable def branchPair (A B : System ι) : System (ι ⊕ ι) :=
  fromBlocks (1 : System ι) 0 0 B * fromBlocks A 0 0 (1 : System ι)

/-- The selector in the plus state and the input register in state rho. -/
noncomputable def plusInput (rho : System ι) : System (ι ⊕ ι) :=
  let half := (2 : ℂ)⁻¹ • rho
  fromBlocks half half half half

/-- Pauli X on the selector tensored with the observable on the system. -/
noncomputable def readout (O : System ι) : System (ι ⊕ ι) := fromBlocks 0 O O 0

/-- Eq. (46): the off-diagonal density blocks retain the interference of distinct words. -/
theorem branch_density (A B rho : System ι) :
    branchPair A B * plusInput rho * (branchPair A B)ᴴ =
      let R := (2 : ℂ)⁻¹ • rho
      fromBlocks (A * R * Aᴴ) (A * R * Bᴴ) (B * R * Aᴴ) (B * R * Bᴴ) := by
  simp [branchPair, plusInput, fromBlocks_multiply, fromBlocks_conjTranspose]

/-- With fixed draws the actual X tensor O readout is half the sum of the two cross
traces. This is the conditional expectation before sampling the branch labels. -/
theorem single_shot_trace (A B O rho : System ι) :
    (readout O * (branchPair A B * plusInput rho * (branchPair A B)ᴴ)).trace =
      (2 : ℂ)⁻¹ * ((O * (B * rho * Aᴴ)).trace + (O * (A * rho * Bᴴ)).trace) := by
  rw [branch_density]
  simp only [readout, fromBlocks_multiply, zero_mul, zero_add, add_zero, Matrix.mul_smul,
    Matrix.smul_mul]
  simp [Matrix.trace, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Matrix.diag]

/-- Averaging an interference block over two independent draws inserts the
weighted mean word on the left and its adjoint on the right, as in Eqs. (48)–(50). -/
theorem independent_cross_block {κ : Type*} [Fintype κ] (p : κ → ℝ)
    (V : κ → System ι) (rho : System ι) :
    (∑ i, ∑ j, (p i * p j) • (V i * rho * (V j)ᴴ)) =
      (∑ i, p i • V i) * rho * (∑ j, p j • V j)ᴴ := by
  simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (p j) (p i)]

/-- Eq. (50): the independent average of the outcomes of the implemented selector
readout is the expectation for the mean word. The identity extends by bilinearity
from probability weights to arbitrary finite real weights. -/
theorem averaged_selector_trace {κ : Type*} [Fintype κ] (p : κ → ℝ)
    (V : κ → System ι) (rho O : System ι) :
    (∑ i, ∑ j, (p i * p j) • (readout O *
        (branchPair (V i) (V j) * plusInput rho * (branchPair (V i) (V j))ᴴ)).trace) =
      (O * ((∑ i, p i • V i) * rho * (∑ j, p j • V j)ᴴ)).trace := by
  let term := fun i j => (p i * p j) • (O * (V i * rho * (V j)ᴴ)).trace
  have split (i j : κ) :
      (p i * p j) • (readout O *
          (branchPair (V i) (V j) * plusInput rho * (branchPair (V i) (V j))ᴴ)).trace =
        (2 : ℂ)⁻¹ * (term j i + term i j) := by
    rw [single_shot_trace]
    simp only [term, Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [← independent_cross_block p V rho]
  simp only [split, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  change (∑ i, ∑ j, (2 : ℂ)⁻¹ * (term j i + term i j)) = ∑ i, ∑ j, term i j
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => term j i)]
  ring

end Qatlib.Papers.RandMPF21.SelectorReadout
