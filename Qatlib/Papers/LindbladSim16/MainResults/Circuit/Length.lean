/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Segment

@[expose] public section

/-!
# The logarithmic segment and repeated channel budget

For a segment of input length at most log 2 the finite full-diamond
error is at most 5/n. A list of independent physical segments pays the
sum of these budgets.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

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

open Qatlib.Concepts.RawChannelWord.CptpWordBound

private theorem logarithmic : (Real.log 2)^2 * Real.exp ((Real.log 2)^2) ≤ 1 := by
  have hs : (Real.log 2)^2 ≤ 1/2 := by
    have h1 : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
    exact (pow_le_pow_left₀ (Real.log_pos one_lt_two).le h1 2).trans (by norm_num)
  have he : Real.exp ((Real.log 2)^2) ≤ 2 := by
    exact (Real.exp_le_exp.mpr (show (Real.log 2)^2 ≤ Real.log 2 by
      linarith only [hs,Real.log_two_gt_d9])).trans_eq (Real.exp_log zero_lt_two)
  exact (mul_le_mul hs he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- A call to the full amplified channel at any prescribed segment
time with scaled length at most log 2. -/
theorem segment_short (L : Lists D m q) {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (hn : 0 < n) (h : n*(t*L.scale) ≤ Real.log 2) :
    finiteDiamondNorm ((segment L ht (L.short_weight ht n h)).map -
      L.spec.flow (n*t) (by positivity)) ≤ ENNReal.ofReal (5/n) := by
  have hs := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left L.size_bound ht)
    (Nat.cast_nonneg n)).trans h
  have he := (geometric_rate hn (mul_nonneg ht L.spec.size_nonneg) hs).trans
    (div_le_div_of_nonneg_right logarithmic (Nat.cast_nonneg n))
  refine (versus_flow L ht _ he).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (1:ℝ) / n ≤ 1 := div_le_self zero_le_one hn'
  rw [show (5:ℝ) / n = (4+1)*(1/(n:ℝ)) by ring]
  exact mul_le_mul_of_nonneg_right (add_le_add_right hu _) (by positivity)

/-- The realized map of equal-duration channel repetitions. -/
theorem run_replicate (C : QuantumChannel D D) (k : ℕ) :
    (run (List.replicate k C)).map = C.map^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,run,pow_succ,← ih]
    rfl

/-- Diamond error of independent subcircuits, using the library's
raw-channel word theorem. -/
theorem replicate_bound {C E : QuantumChannel D D} {b : ℝ} (hb : 0 ≤ b)
    (he : finiteDiamondNorm (C.map - E.map) ≤ ENNReal.ofReal b) (k : ℕ) :
    finiteDiamondNorm ((run (List.replicate k C)).map - E.map ^ k) ≤ ENNReal.ofReal (k*b) := by
  let s : ApproxStep D := ⟨C,E,b⟩
  have h := (g2 D (List.replicate k s) (by
    intro v hv
    have hx : v = s := (List.mem_replicate.mp hv).2
    subst v
    exact ⟨hb,he⟩)).1
  simpa only [actualWord,idealWord,budget,List.map_replicate,List.sum_replicate,
    nsmul_eq_mul,run_replicate,s] using h

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
