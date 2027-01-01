/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Preparation.Word
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One-jump probability gap at fixed normalized time

The sum over all possible jump times compensates for the decreasing
step duration. Its prefactor remains bounded below for all r ≥ 1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Preparation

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

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

/-- A constant segment split into r steps. -/
def step (r : ℕ) := Real.log 2 / r

theorem step_nonneg (r : ℕ) : 0 ≤ step r := div_nonneg (Real.log_pos one_lt_two).le
  (Nat.cast_nonneg _)

theorem accumulated (hr : 0 < r) : r*step r = Real.log 2 :=
  mul_div_cancel₀ _ (by positivity)

/-- Common squared coefficient mass to the r-th power. -/
def partition (r : ℕ) := (1+2*step r+(step r/2)^2)^r

theorem partition_pos (r : ℕ) : 0 < partition r := by
  have h := step_nonneg r
  rw [partition]
  positivity

theorem partition_eq (f : Table n) (r : ℕ) :
    ((data f).rows (step r)).weight^r = partition r := by
  rw [Lists.weight_eq _ (step_nonneg r),normalized,zero_energy,partition]
  congr 1
  ring

theorem partition_le (hr : 0 < r) : partition r ≤ 4 := by
  let f : Table 0 := fun _ => true
  rw [←partition_eq f]
  exact (data f).short_weight (step_nonneg r) r
    (by rw [normalized,mul_one,accumulated hr])

/-- Probability of the true-side address, summed over all positions
of the unique non-bypass symbol. -/
def expected (f : Table n) (s : SignCube (Fin n)) (r : ℕ) :=
  ∑ k : Fin r, ‖beforeWord ((data f).rows (step r)) none (zeroLabel (width n) 1)
    (pulse s k)‖^2

def prefactor (r : ℕ) := Real.log 2 * (1+step r/2)^(r-1) / partition r

theorem expected_eq (f : Table n) (s : SignCube (Fin n)) (hr : 0 < r) :
    expected f s r = prefactor r * amplitude f (s,true)^2 := by
  simp only [expected,before_word_law,pulse_product _ _ (step_nonneg r),partition_eq,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,prefactor]
  rw [←accumulated hr]
  ring

theorem prefactor_le (hr : 0 < r) : 1/8 ≤ prefactor r := by
  have h := step_nonneg r
  have hp : 1 ≤ (1+step r/2)^(r-1) := one_le_pow₀ (by linarith only [h])
  rw [prefactor,le_div_iff₀ (partition_pos r)]
  linarith only [partition_le hr,mul_le_mul_of_nonneg_left hp (Real.log_pos one_lt_two).le,
    Real.log_two_gt_d9]

/-- A single changed coefficient pair has an observable effect much
larger than the code resolution. -/
theorem expected_gap {f f' : Table n} {s : SignCube (Fin n)}
    (h : f s ≠ f' s) (hr : 0 < r) :
    3*accuracy n < |expected f s r - expected f' s r| := by
  have hl := prefactor_le hr
  rw [expected_eq f s hr,expected_eq f' s hr,←mul_sub,abs_mul,
    abs_of_nonneg (by linarith only [hl] : 0 ≤ prefactor r),gap h,accuracy]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
  field_simp
  norm_num

end Qatlib.Papers.LindbladSim16.MainResults.Preparation
