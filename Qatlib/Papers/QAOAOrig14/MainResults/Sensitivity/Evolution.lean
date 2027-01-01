/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Clauses
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Angle sensitivity of a QAOA layer

Start with the one-parameter matrix exponential. The Euclidean operator
norm is essential to prevent any dimension-dependent loss when
composing the gates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError

namespace Sensitivity

/-- Norm of the generator for a single spin flip. -/
theorem bit_norm (v : V) : ‖bitX v‖ ≤ 1 := by
  apply l2_norm_unitary_le_one
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,bitX_hermitian]
  exact bitX_sq v

/-- The mixer generator has norm at most the number of sites. -/
theorem mixer_bound : ‖mixer V‖ ≤ (Fintype.card V : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simpa using! Finset.sum_le_sum (s := Finset.univ) fun v _ => bit_norm (V := V) v

/-- The cost generator has norm at most the number of clauses. -/
theorem driver_bound (C : Clauses V I) : ‖driver C.cost‖ ≤ (Fintype.card I : ℝ) := by
  rw [driver,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro x
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (C.cost_range x).1]
  exact (C.cost_range x).2

variable {A : Matrix (V → Bool) (V → Bool) ℂ}

local instance : NormedAlgebra ℝ (Matrix (V → Bool) (V → Bool) ℂ) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

/-- Differentiation in real time of the physical propagator. -/
theorem evolve_derivative (t : ℝ) :
    HasDerivAt (fun r => evolve r A) (evolve t A * ((-Complex.I) • A)) t := by
  simpa only [evolve,neg_smul,smul_neg] using
    hasDerivAt_exp_smul_const ((-Complex.I) • A) t

/-- Varying one time parameter costs at most the generator norm per
unit change, globally in time. -/
theorem evolve_bound (ha : Aᴴ = A) (s t : ℝ) :
    ‖evolve s A - evolve t A‖ ≤ ‖A‖ * |s - t| := by
  have h : LipschitzWith ‖A‖₊ (fun r => evolve r A) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun r => (evolve_derivative r).differentiableAt)
    intro r
    rw [(evolve_derivative r).deriv]
    change ‖_‖ ≤ ‖A‖
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg A) (l2_norm_unitary_le_one (evolve_unitary r ha))
  simpa only [dist_eq_norm,Real.norm_eq_abs,coe_nnnorm] using h.dist_le_mul s t

end Sensitivity

end Qatlib.Papers.QAOAOrig14.MainResults
