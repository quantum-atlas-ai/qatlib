/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Branches

@[expose] public section

/-!
# Squared preparation weights of the short step

The denominator in Eq. (58) is the sum of the squared row masses.
The Hamiltonian row contains the identity and all products of jump terms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Decomposition

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

namespace Lists

variable (L : Lists D m q)

/-- Eq. (62), allowing a vanishing jump row. -/
theorem jump_mass (t : ℝ) (j : Fin m) :
    (L.rows t).mass (some j) = Real.sqrt t * L.c j := by
  simp only [Rows.mass,rows,c,coefficientMass,Fintype.sum_sum_type,
    coeff,norm_zero,Finset.sum_const_zero,zero_add,add_zero,
    norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg t),Finset.mul_sum]

/-- Eq. (63). -/
theorem drift_mass {t : ℝ} (ht : 0 ≤ t) :
    (L.rows t).mass none = 1 + t*L.h + (t/2)*L.v := by
  simp only [Rows.mass,rows,h,v,coefficientMass,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_unique,coeff,norm_one,norm_mul,norm_div,norm_neg,Complex.norm_of_nonneg ht,
    Complex.norm_I,Complex.norm_ofNat,norm_star,one_mul,← Finset.mul_sum,
    ← Finset.sum_mul,c,sq]
  ring

/-- Eq. (68) with no normalization or small-time assumptions. -/
theorem weight_eq {t : ℝ} (ht : 0 ≤ t) :
    (L.rows t).weight = 1 + 2*t*L.scale + (t*((L.scale+L.h)/2))^2 := by
  rw [Rows.weight,Fintype.sum_option,drift_mass _ ht]
  simp only [jump_mass,mul_pow,Real.sq_sqrt ht,← Finset.mul_sum,scale,v]
  ring

theorem weight_ge {t : ℝ} (ht : 0 ≤ t) : 1 ≤ (L.rows t).weight := by
  rw [L.weight_eq ht]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg zero_le_two ht) L.scale_nonneg)) (sq_nonneg _)

theorem weight_pos {t : ℝ} (ht : 0 ≤ t) : 0 < (L.rows t).weight :=
  zero_lt_one.trans_le (L.weight_ge ht)

end Lists

end Qatlib.Papers.LindbladSim16.MainResults.Decomposition
