/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.EntryRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A precision bound independent of the dimension of the Hilbert space

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}


namespace TwoSides

/-- An entrywise M-bound for a row- and column-sparse matrix gives the operator
estimate dM. The input need not be Hermitian. -/
theorem schur {M : ℝ} (hs : Sparse d A) (hm : 0 ≤ M)
    (hb : ∀ i j, ‖A i j‖ ≤ M) : ‖A‖ ≤ d*M := by
  rw [←StarAlgEquiv.norm_map (Matrix.toEuclideanCLM (n:=Fin D) (𝕜:=ℂ)) A]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact action_bound hs hb x.ofLp

/-- A support-preserving matrix change also preserves both sparsity bounds. -/
theorem restriction {B : Operator D} (hs : Sparse d A)
    (hz : ∀ i j, A i j = 0 → B i j = 0) : Sparse d B := by
  constructor
  · intro i
    refine (Finset.card_le_card ?_).trans (hs.1 i)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
      (Finset.mem_filter.mp hj).2 (hz i j h)⟩
  · intro j
    refine (Finset.card_le_card ?_).trans (hs.2 j)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
      (Finset.mem_filter.mp hi).2 (hz i j h)⟩

/-- A component absent from the original matrix is absent in the rounded error. -/
theorem residual_sparse (M : ℝ) (l : ℕ) (hs : Sparse d A) :
    Sparse d (DyadicValue.matrix M l A - A) := by
  apply restriction hs
  intro i j hz
  rw [Matrix.sub_apply,DyadicValue.matrix,Matrix.of_apply,hz,sub_zero]
  apply Complex.ext <;> simp [DyadicValue.approximate,DyadicValue.zero]

/-- The operator error is at most twice the support bound times the quantization step. -/
theorem precision {M : ℝ} (hp : 0 < M) (l : ℕ) (hs : Sparse d A) :
    ‖DyadicValue.matrix M l A - A‖ ≤ 2*d*DyadicValue.step M l := by
  have hb (i j : Fin D) :
      ‖(DyadicValue.matrix M l A - A) i j‖ ≤ 2*DyadicValue.step M l :=
    DyadicValue.distance hp l (A i j)
  have hx := DyadicValue.positive hp l
  exact (schur (residual_sparse M l hs) (by positivity) hb).trans_eq (by ring)

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
