/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Law

@[expose] public section

/-!
# Activity of a single pair of labels

The probability of a non-bypass symbol depends on the jump mass and the
Hamiltonian mass separately. We retain the exact expression, including
the second-order term in the denominator.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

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

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

/-- Pair that bypasses the system unitary. -/
def bypass (m q : ℕ) : Option (Fin m) × Label m q := (none,zeroLabel m q)

variable (L : Lists D m q)

theorem bypass_law {t : ℝ} (ht : 0 ≤ t) :
    law (L.rows t) (bypass m q) = 1+t*L.h + t/2*L.v := by
  change (L.rows t).mass none * ‖(1:ℂ)‖ = _
  rw [norm_one,mul_one,L.drift_mass ht]

/-- Actual probability of a non-bypass outcome at the prepared controls. -/
def activity (t : ℝ) :=
  1-‖before (L.rows t) none (zeroLabel m q) (bypass m q)‖^2

theorem activity_eq {t : ℝ} (ht : 0 ≤ t) :
    activity L t = (t*(L.h+3/2*L.v) + (t*((L.scale+L.h)/2))^2) / (L.rows t).weight := by
  rw [activity,before_law,bypass_law L ht]
  field_simp [(L.weight_pos ht).ne']
  rw [L.weight_eq ht,Lists.scale]
  ring

theorem activity_law {t : ℝ} (ht : 0 ≤ t) :
    (L.rows t).weight - law (L.rows t) (bypass m q) = activity L t * (L.rows t).weight := by
  rw [activity,before_law,sub_mul,one_mul,div_mul_cancel₀ _ (L.weight_pos ht).ne']

/-- The leading linear upper bound in Eq. (103) holds without a remainder. -/
theorem activity_le {t : ℝ} (ht : 0 ≤ t) :
    activity L t ≤ t*(L.h+3/2*L.v) := by
  rw [activity_eq L ht,div_le_iff₀ (L.weight_pos ht)]
  have hg : L.h ≤ L.scale := le_add_of_nonneg_right L.v_nonneg
  have ha : 0 ≤ (L.scale+L.h)/2 :=
    div_nonneg (add_nonneg L.scale_nonneg L.h_nonneg) zero_le_two
  have hb := mul_le_mul_of_nonneg_left (show (L.scale+L.h)/2 ≤ L.scale by linarith) ht
  have hc : t*L.scale ≤ t*(L.h+3/2*L.v) := by
    rw [Lists.scale]
    exact mul_le_mul_of_nonneg_left (by linarith [L.v_nonneg]) ht
  have hs := mul_nonneg ht L.scale_nonneg
  have he := mul_le_mul_of_nonneg_left (L.bracket ht).1 (hs.trans hc)
  linarith only [he,pow_le_pow_left₀ (mul_nonneg ht ha) hb 2,
    mul_le_mul_of_nonneg_left hc hs,sq_nonneg (t*L.scale)]

theorem activity_bound {t : ℝ} (ht : 0 ≤ t) :
    activity L t ≤ 3/2 * (t*L.scale) := by
  refine (activity_le L ht).trans ?_
  rw [Lists.scale]
  linarith only [mul_nonneg ht L.h_nonneg]

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
