/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Accuracy

@[expose] public section

/-!
# The actual mean before taking any limit

The first-order term is t(c₀ + 3v/2). The error in this expression is
nonpositive and bounded in magnitude by three times the squared scale.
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

variable (L : Lists D m q)

/-- The activity is within the stated uniform quadratic error of the
input-dependent linear term, including purely Hamiltonian inputs. -/
theorem activity_remainder {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t*(L.h+3/2*L.v) - activity L t ∧
    t*(L.h+3/2*L.v) - activity L t ≤ 3*(t*L.scale)^2 := by
  let y := t*(L.h+3/2*L.v)
  have hy : 0 ≤ y := mul_nonneg ht (add_nonneg L.h_nonneg
    (mul_nonneg (by norm_num) L.v_nonneg))
  have hb : y ≤ 3/2*(t*L.scale) := by
    unfold y
    rw [Lists.scale]
    linarith only [mul_nonneg ht L.h_nonneg]
  have he : y*(1-2*t*L.scale) ≤ activity L t := by
    refine (mul_le_mul_of_nonneg_left (sub_nonneg.mp (L.parameter_remainder ht).1) hy).trans ?_
    rw [activity_eq L ht,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (L.weight_pos ht).le
  refine ⟨sub_nonneg.mpr (activity_le L ht),?_⟩
  change y - activity L t ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right hb (mul_nonneg ht L.scale_nonneg)]

/-- Mean at r equal steps with total size log 2. This identifies the
correct leading mean in place of the constant in Eq. (104). -/
theorem mean_interval {t : ℝ} (ht : 0 ≤ t) (hs : 0 < L.scale)
    (hn : 0 < n) (h : n*(t*L.scale) = Real.log 2) :
    0 ≤ (L.h+3/2*L.v)*Real.log 2/L.scale - n*activity L t ∧
    (L.h+3/2*L.v)*Real.log 2/L.scale - n*activity L t ≤
      3*(Real.log 2)^2/n := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [← h,show (L.h + 3/2*L.v) * (n*(t*L.scale)) / L.scale =
    n*(t*(L.h+3/2*L.v)) by field_simp,← mul_sub]
  have hu := activity_remainder L ht
  exact ⟨mul_nonneg hn'.le hu.1,(mul_le_mul_of_nonneg_left hu.2 hn'.le).trans_eq
    (by field_simp)⟩

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
