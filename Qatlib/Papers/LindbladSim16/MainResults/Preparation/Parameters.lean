/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Preparation.Failure
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Register
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Accuracy
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Accuracy, truncation and register size in the encoding test

Use r = 4ⁿ and an error allowance of 1/r. The verified cutoff discards
at most 1/r² probability. Explicit records still fit quadratically many
wires in n, even as r increases exponentially.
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

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

/-- Segment length in steps. -/
def stages (n : ℕ) := 2^(2*n)

def tolerance (n : ℕ) : ℝ := 1/stages n

def records (n : ℕ) := cutoff (tolerance n)

def register (n : ℕ) := (5+4*n)*records n

theorem stages_pos (n : ℕ) : 0 < stages n := by rw [stages]; positivity

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by rw [tolerance,stages]; positivity

theorem records_pos (n : ℕ) : 1 ≤ records n := cutoff_pos _

theorem omitted (f : Table n) :
    (∑ a : Fin (stages n) → Letter n, if records n < count (bypass (width n) 1) a then
      ‖beforeWord ((data f).rows (step (stages n))) none (zeroLabel (width n) 1) a‖^2
      else 0) ≤ tolerance n ^ 2 :=
  discarded_probability (data f) (step_nonneg _) (by
    rw [normalized,mul_one,accumulated (stages_pos n)]) (tolerance_pos n)

theorem record_log (n : ℕ) :
    Real.log (32/min ((tolerance n)^2) 1) = (5+4*(n:ℝ))*Real.log 2 := by
  have ht : tolerance n ≤ 1 := by
    rw [tolerance,div_le_one (by exact_mod_cast stages_pos n)]
    exact_mod_cast stages_pos n
  have he : 32/(tolerance n)^2 = (2:ℝ)^(5+4*n) := by
    rw [tolerance,stages,pow_add,show 4*n = (2*n)*2 by ring,pow_mul (2:ℝ) (2*n) 2]
    push_cast
    field_simp
    norm_num
  rw [min_eq_left (pow_le_one₀ (tolerance_pos n).le ht),he,Real.log_pow]
  push_cast
  rfl

theorem record_bound (hn : 8 ≤ n) : records n ≤ 198*n := by
  have he := cutoff_bound (tolerance_pos n)
  rw [record_log] at he
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (5+4*(n:ℝ))*Real.log 2 ≤ 9*n := by
    linarith only [hn',mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
      (show (0:ℝ) ≤ 5+4*n by positivity)]
  have hl : 1 ≤ Real.log (1+(5+4*(n:ℝ))*Real.log 2/8) := by
    rw [←Real.exp_le_exp,Real.exp_log (by positivity)]
    linarith only [Real.exp_one_lt_d9,Real.log_two_gt_d9,
      mul_le_mul_of_nonneg_right hn' (Real.log_pos one_lt_two).le]
  have hd := (div_le_self (show 0 ≤ (5+4*(n:ℝ))*Real.log 2 by positivity) hl).trans hu
  have h : (records n:ℝ) ≤ 198*n := by
    rw [records]
    linarith only [hn',he,hd]
  exact_mod_cast h

theorem register_bound (hn : 8 ≤ n) : register n ≤ 1782*n^2 := by
  refine (Nat.mul_le_mul (show 5+4*n ≤ 9*n by omega) (record_bound hn)).trans_eq ?_
  ring

/-- A concrete compressed register exists for this very cutoff. -/
theorem fits (n : ℕ) :
    Nonempty (Encoding n (stages n) (records n) (Fin (register n))) := by
  have hm : 1 ≤ 2^n := one_le_pow₀ one_le_two
  have hc := small_card (bypass (width n) 1) (stages n) (records n)
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,label_count] at hc
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin,dimension,Fintype.card_fin,register,pow_mul]
  refine hc.trans (Nat.pow_le_pow_left ?_ _)
  rw [width,stages,pow_add,mul_comm 4 n,mul_comm 2 n,pow_mul,pow_mul]
  have h₄ : 1 ≤ (2^n)^4 := one_le_pow₀ hm
  have h₃ := Nat.mul_le_mul (show 2^n*2+1 ≤ 4*2^n by omega)
    (show 1+1+2^n*2*1^2 ≤ 4*2^n by omega)
  norm_num
  linarith only [h₄,Nat.mul_le_mul_left ((2^n)^2) h₃]

end Qatlib.Papers.LindbladSim16.MainResults.Preparation
