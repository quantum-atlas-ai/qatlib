/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation.Telescoping
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Lipschitz perturbation bound for exact finite-dimensional Lindblad flows
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation

open Matrix hiding gram
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Collision

variable {D m r : ℕ} {t η : ℝ} (S T : Spec D m)

private theorem arbitrarily_fine {x y a : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℕ, 0 < (n:ℝ) → x ≤ y+a/n) : x ≤ y := by
  by_contra! hxy
  have hd : 0 < x-y := sub_pos.mpr hxy
  obtain ⟨n,hn⟩ := exists_nat_gt (a/(x-y))
  have hp := lt_of_le_of_lt (div_nonneg ha hd.le) hn
  have ht : a/(n:ℝ) < x-y :=
    (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hn)
  linarith only [h n hp,ht]

/-- A telescoping estimate on arbitrarily fine partitions removes
the quadratic remainders of both semigroups. -/
theorem flow (ht : 0 ≤ t) (X : Joint D r) :
    (tensorLeft (S.flow t ht) X - tensorLeft (T.flow t ht) X).traceNorm ≤
      t*distance S T*X.traceNorm := by
  have ha : 0 ≤ t^2*remainder S T*X.traceNorm :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (remainder_nonneg _ _)) (Matrix.traceNorm_nonneg _)
  refine arbitrarily_fine ha ?_
  intro n hn
  have hp : 0 ≤ t/(n:ℝ) := div_nonneg ht hn.le
  have he (U : Spec D m) : U.flow _ hp ^ n = U.flow t ht := by
    rw [U.flow_power hp]
    simp only [mul_div_cancel₀ _ hn.ne']
  have h := repeated S T hp n X
  rw [he,he] at h
  refine h.trans_eq ?_
  field_simp

/-- No input-state restriction, dimension cutoff or small-time
hypothesis is needed for this bound. -/
theorem flow_diamond (ht : 0 ≤ t) :
    finiteDiamondNorm (S.flow t ht - T.flow t ht) ≤
      ENNReal.ofReal (t * distance S T) := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _
    (mul_nonneg ht (distance_nonneg S T))).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub]
  exact flow S T ht X

end Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation
