/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalPauli.Dictionary
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Step
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Replacing a jump coefficient matrix by a square factor
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.JumpFactor

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli (combine)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D n k m p q r : ℕ}

/-- Fix the operator alphabet and vary only the coefficient matrix. -/
def jumps (U : Fin q → Operator D) (C : Matrix (Fin m) (Fin q) ℂ) (j : Fin m) :=
  combine U (C j)

/-- A square factor always exists, including for a singular Gram
matrix or an empty list of jumps. This is classical preprocessing. -/
theorem factor (C : Matrix (Fin m) (Fin q) ℂ) :
    ∃ R : Matrix (Fin q) (Fin q) ℂ, Rᴴ * R = Cᴴ * C := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self C
  obtain ⟨R,hR,_,he⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hp.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hp.nonneg)
  exact ⟨R,by rw [show Rᴴ = R from hR.star_eq,he]⟩

variable (U : Fin q → Operator D)

private theorem sandwich (c : Fin q → ℂ) (X : Operator D) :
    combine U c * X * (combine U c)ᴴ =
      ∑ i, ∑ j, (star (c j)*c i) • (U i * X * (U j)ᴴ) := by
  simp only [combine,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  exact Finset.sum_comm

/-- The gain map depends on the entire list of jumps only through
the Gram matrix of their coefficients in the fixed alphabet. -/
theorem gain_formula (C : Matrix (Fin m) (Fin q) ℂ) (X : Operator D) :
    gain (jumps U C) X =
      ∑ i, ∑ j, (Cᴴ*C) j i • (U i * X * (U j)ᴴ) := by
  rw [gain_apply]
  simp only [jumps,sandwich]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.mul_apply,Finset.sum_smul]
    simp only [Matrix.conjTranspose_apply]

theorem same_gain {C : Matrix (Fin m) (Fin q) ℂ} {R : Matrix (Fin p) (Fin q) ℂ}
    (h : Rᴴ*R = Cᴴ*C) : gain (jumps U R) = gain (jumps U C) := by
  apply LinearMap.ext
  intro X
  rw [gain_formula,gain_formula,h]

end Qatlib.Papers.LindbladSim16.MainResults.JumpFactor
