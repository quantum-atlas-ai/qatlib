/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Result

@[expose] public section

/-!
# The original and recomputed dilution states are close
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Dilution

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

private theorem square {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    (a-b)^2 ≤ a^2-b^2 := by
  linarith only [mul_nonneg hb (sub_nonneg.mpr ha)]

theorem amplitude_distance {x y : ℝ} (hy : 0 ≤ y) (he : y ≤ x) (hu : x ≤ 1) :
    (∑ b, (amplitude x b - amplitude y b)^2) ≤ 2*(x^2-y^2) := by
  have h₀ := hy.trans he
  have ha : x^2 ≤ 1 := pow_le_one₀ h₀ hu
  have hb : y^2 ≤ x^2 := pow_le_pow_left₀ hy he 2
  have hc := square (Real.sqrt_nonneg (1-x^2))
    (Real.sqrt_le_sqrt (sub_le_sub_left hb 1))
  rw [Real.sq_sqrt (sub_nonneg.mpr (hb.trans ha)),Real.sq_sqrt (sub_nonneg.mpr ha)] at hc
  rw [Fintype.sum_bool]
  simp only [amplitude,ite_true,Bool.false_eq_true,ite_false]
  linarith only [hc,square hy he]

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- Keeping the original dilution angle changes the actual extra
qubit by at most the amplitude budget used for truncation. -/
theorem angle_distance (hw : R.weight^r ≤ 4) (ht : tail z (law R) r h ≤ η^2) :
    (∑ b, (amplitude (R.root^r / 2) b -
      amplitude ((compressed R z r h).root^1 / 2) b)^2) ≤ η^2 := by
  let C := compressed R z r h
  have hx : (R.root^r)^2 = R.weight^r := by
    rw [← pow_mul,mul_comm r,pow_mul,R.root_sq]
  have hy : (C.root^1)^2 = C.weight := by rw [pow_one,C.root_sq]
  have hs : C.root^1 ≤ R.root^r := by
    apply le_of_sq_le_sq _ (show 0 ≤ R.root^r from pow_nonneg (Real.sqrt_nonneg _) _)
    rw [hx,hy]
    exact compressed_weight R z r h
  refine (amplitude_distance (dilution_nonneg C 1)
    (div_le_div_of_nonneg_right hs zero_le_two) (dilution_le R hw)).trans ?_
  rw [div_pow,div_pow,hx,hy]
  have he : R.weight^r-C.weight ≤ 2*η^2 :=
    (weight_loss R z r h).trans (mul_le_mul_of_nonneg_left ht zero_le_two)
  linarith only [he]

end Qatlib.Papers.LindbladSim16.MainResults.Dilution
