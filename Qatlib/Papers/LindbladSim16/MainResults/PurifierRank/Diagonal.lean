/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mirror.Sector

@[expose] public section

/-!
# Diagonal tests distinguish transported control reflections
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PurifierRank

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Papers.LindbladSim16.MainResults.Mirror

variable {n r h : ℕ} {I A B : Type}

variable [Fintype I] [DecidableEq I] (U : Matrix I I ℂ) (p : I → Bool)

/-- Probability of acceptance after the inverse basis change. -/
def mass (x : I) := ∑ i, if p i then ‖U x i‖^2 else 0

omit [DecidableEq I] in
theorem mass_nonneg (x : I) : 0 ≤ mass U p x := by
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem diagonal (x : I) :
    (U * mask p * Uᴴ) x x = (mass U p x:ℂ) := by
  rw [Matrix.mul_apply,mass,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mask,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  cases hp : p i <;> simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- The sum over all basis probes is exactly the rank of the
untouched subspace of control labels. -/
theorem sum_mass (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
    ∑ x, mass U p x = ∑ i, if p i then (1:ℝ) else 0 := by
  have he : Uᴴ * U = 1 := hu.1
  have ht : (U * mask p * Uᴴ).trace = (mask p).trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,he,Matrix.one_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  simp only [Matrix.trace,Matrix.diag_apply,diagonal] at ht
  rw [ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hp : p i <;> simp [mask,hp]

/-- Probability of observing the original state again after the
conjugated reflection, independent of global phase. -/
theorem return_probability (hu : U ∈ Matrix.unitaryGroup _ ℂ) (x : I) :
    ‖through U p x x‖^2 = (1-2*mass U p x)^2 := by
  have he : U * Uᴴ = 1 := hu.2
  rw [through,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,he,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sub_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul,diagonal,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Qatlib.Papers.LindbladSim16.MainResults.PurifierRank
