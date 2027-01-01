/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Wires

@[expose] public section

/-!
# Dimension-four norm estimates for arbitrary local gates

A one-entry change has operator norm at most the magnitude of that
entry. Applied to 4 × 4 matrices this gives a uniform entry grid bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem entry_unit {U : Matrix I I ℂ} (h : U ∈ Matrix.unitaryGroup _ ℂ) (i j : I) :
    ‖U i j‖ ≤ 1 := by
  have he : Uᴴ * U = 1 := h.1
  have hs : ∑ k, ‖U k j‖^2 = 1 := by
    have hh := congrArg (fun M : Matrix I I ℂ => (M j j).re) he
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Matrix.one_apply_eq,Complex.one_re] at hh
    simpa only [Complex.normSq_eq_norm_sq] using hh
  have ht := Finset.single_le_sum (s := Finset.univ) (f := fun k => ‖U k j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hs] at ht
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp ht

theorem local_unit (i j : I) : ‖(Matrix.single i j (1:ℂ))‖ ≤ 1 := by
  have he (a : I) : ‖Matrix.single a j (1:ℂ)‖^2 = ‖Matrix.single j j (1:ℂ)‖ := by
    rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
    simp
  rw [← sq_le_one_iff₀ (norm_nonneg _),he]
  nlinarith only [he j]

theorem single_bound (i j : I) (c : ℂ) :
    ‖Matrix.single i j c‖ ≤ ‖c‖ := by
  have he : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (local_unit i j)

theorem local_bound (M : Local) {x : ℝ} (h : ∀ i j, ‖M i j‖ ≤ x) :
    ‖M‖ ≤ 16*x := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Pair, ∑ _j : Pair, x := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => (single_bound i j _).trans (h i j)
    _ = _ := by norm_num [Pair]; ring

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
