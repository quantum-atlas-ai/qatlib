/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Moment
public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Tuning
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A nonasymptotic upper tail for bounded mean

Taking the generating variable equal to the cutoff gives a factorial
upper bound. The hypotheses keep the total squared mass separate from
the probability of a non-bypass symbol.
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

private theorem moment_bound {W d : ℝ} (hw : 0 < W) (hd : 0 ≤ d)
    (hm : n*d ≤ 2 * Real.log 2 * W) (hb : W^n ≤ 4) (hh : 1 ≤ h) :
    (W+((h : ℝ)-1)*d)^n ≤ 4*4^h := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  let x := (h:ℝ)*d/W
  have hg : W+((h:ℝ)-1)*d ≤ W * Real.exp x := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hw.le
    rw [mul_add,mul_one,show W*x = h*d by unfold x; field_simp] at he
    linarith only [hd,he]
  have hx : n*x ≤ h*(2*Real.log 2) := by
    unfold x
    rw [← mul_div_assoc,div_le_iff₀ hw]
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg h)]
  have hn := pow_le_pow_left₀ (add_nonneg hw.le
    (mul_nonneg (sub_nonneg.mpr hh') hd)) hg n
  rw [mul_pow,← Real.exp_nat_mul] at hn
  refine hn.trans (mul_le_mul hb ?_ (Real.exp_pos _).le (by norm_num))
  exact (Real.exp_le_exp.mpr hx).trans_eq (by rw [Real.exp_nat_mul,Tuning.exp_twice])

/-- A direct tail bound for finite words with total mass at most four.
The threshold h need not be below the word length. -/
theorem tail_bound [Fintype A] [DecidableEq A] (z : A) {f : A → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hw : 0 < ∑ a, f a)
    (hm : n*((∑ a, f a)-f z) ≤ 2*Real.log 2*(∑ a, f a))
    (hb : (∑ a, f a)^n ≤ 4) (hh : 1 ≤ h) :
    tail z f n h ≤ 4*4^h/h.factorial := by
  have hu : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hd := sub_nonneg.mpr (Finset.single_le_sum (f := f) (fun x _ => hf x)
    (Finset.mem_univ z))
  have ht := (tail_moment z hf hu n h).trans (moment_bound hw hd hm hb hh)
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos h)]
  refine (mul_le_mul_of_nonneg_left ?_ (tail_nonneg z hf n h)).trans ht
  exact_mod_cast Nat.factorial_le_pow h

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
