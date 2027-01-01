/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Preparation.Obstruction
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Reflections

@[expose] public section

/-!
# Tensor products of control-register basis changes

The columns of a repeated independent preparation are products over
coordinates. These identities retain the exact adjoint and projection
semantics used by both reflections.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mirror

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

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Independent copies of the same control operation on r slots. -/
def parallel (r : ℕ) (U : Matrix K K ℂ) : Matrix (Fin r → K) (Fin r → K) ℂ :=
  Matrix.of fun x y => ∏ i, U (x i) (y i)

omit [DecidableEq K] in
theorem parallel_mul (r : ℕ) (U V : Matrix K K ℂ) :
    parallel r U * parallel r V = parallel r (U*V) := by
  ext x y
  simp only [parallel,Matrix.mul_apply,Matrix.of_apply,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i : Fin r => fun k => U (x i) k * V k (y i))).symm

omit [Fintype K] [DecidableEq K] in
theorem parallel_adjoint (r : ℕ) (U : Matrix K K ℂ) :
    (parallel r U)ᴴ = parallel r Uᴴ := by
  ext x y
  simp [parallel]

omit [Fintype K] in
theorem parallel_one (r : ℕ) : parallel r (1 : Matrix K K ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [parallel]
  · rw [Matrix.one_apply_ne h,parallel,Matrix.of_apply]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem parallel_unitary {U : Matrix K K ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ) (r : ℕ) :
    parallel r U ∈ Matrix.unitaryGroup _ ℂ := by
  have he : U * Uᴴ = 1 := hu.2
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,parallel_adjoint,
    parallel_mul,he,parallel_one]

/-- Orthogonal projection onto a chosen set of basis states. -/
def mask (a : K → Bool) : Matrix K K ℂ :=
  Matrix.diagonal fun i => if a i then 1 else 0

theorem mask_projector (a : K → Bool) : IsOrthogonalProjector (mask a) := by
  constructor
  · change mask a * mask a = mask a
    rw [mask,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  · change star (mask a) = mask a
    rw [mask,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    rw [Pi.star_apply]
    split <;> simp

/-- The selected reflection after conjugation by an actual unitary. -/
def through (U : Matrix K K ℂ) (a : K → Bool) :=
  U * (1 - (2:ℂ) • mask a) * Uᴴ

theorem through_unitary {U : Matrix K K ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (a : K → Bool) : through U a ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (mul_mem hu (by
    rw [←neg_sub,Matrix.mem_unitaryGroup_iff,star_neg,neg_mul_neg,
      ←Matrix.mem_unitaryGroup_iff]
    exact reflectionAbout_unitary (mask_projector a))) (adjoint_unitary hu)

/-- On a column with a single contributing selected label, the
off-diagonal entries of the reflection are a product of amplitudes. -/
theorem through_entry {U : Matrix K K ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    {a : K → Bool} {z x : K} (hz : a z = true)
    (hy : ∀ y, a y = true → y ≠ z → U z y = 0) (hx : x ≠ z) :
    through U a x z = -2 * U x z * star (U z z) := by
  have he : U*Uᴴ = 1 := hu.2
  rw [through,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,he,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_apply,Matrix.one_apply_ne hx,
    Matrix.smul_apply,Matrix.mul_apply,Finset.sum_eq_single z]
  · rw [mask,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    simp [hz]
    ring
  · intro y _ h
    rw [mask,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    cases h' : a y
    · simp
    · rw [hy y h' h,star_zero,mul_zero]
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.Mirror
