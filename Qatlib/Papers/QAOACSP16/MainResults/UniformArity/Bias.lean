/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The balancing probability and its asymmetric shift

The main sign is biased to equalize the probabilities of positive
and negative responses away from the overridden rows. The centered
derivative nevertheless has a nontrivial shift modulo one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open PredicateFour.CSPFamily PredicateFour.Typicality Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Number of assignments to the h auxiliary inputs. -/
def size (h : ℕ) := (2:ℝ)^h

/-- Probability of a positive sign. -/
def bias (h : ℕ) := (size h-3)/(2*size h-4)

variable {h : ℕ} (hh : 3 ≤ h)
include hh

/-- There are at least eight auxiliary rows. -/
theorem eight : 8 ≤ size h :=
  le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) hh)

/-- Uniform bounds on the positive sign probability. -/
theorem bias_range : 3/8 ≤ bias h ∧ bias h ≤ 1/2 := by
  have ht := eight hh
  unfold bias
  rw [le_div_iff₀ (by linarith),div_le_iff₀ (by linarith)]
  constructor <;> linarith

/-- Independent first choice for each label. -/
def signs (_hh : 3 ≤ h) : FinDist Bool where
  prob p := if p then bias h else 1-bias h
  nonneg p := by
    obtain ⟨ha,hb⟩ := bias_range _hh
    cases p <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  sum_one := by simp

/-- Marginal expectation over the possibly biased sign. -/
theorem expect (f : Bool → ℝ) :
    (signs hh).expect f = bias h*f true + (1-bias h)*f false := by
  simp [FinDist.expect,signs]

/-- The non-overridden mass carried by either sign is the same. -/
theorem balance :
    bias h * (1-1/size h) = (1-bias h) * (1-3/size h) := by
  have hn : 0 < size h := by linarith [eight hh]
  have ht : 0 < 2*size h-4 := by linarith [eight hh]
  have hb : 1 - bias h = (size h-1)/(2*size h-4) := by
    rw [eq_div_iff ht.ne',sub_mul,bias,div_mul_cancel₀ _ ht.ne']
    ring
  rw [hb,bias,div_mul_eq_mul_div,div_mul_eq_mul_div]
  refine congrArg (· / (2*size h-4)) ?_
  field_simp

/-- The random offset before division by the auxiliary table size. -/
def shift (p : Bool) : ℝ := if p then 1 else -3

/-- The law of the shift alone has a strictly negative mean. -/
theorem shift_bounds :
    -3/2 ≤ (signs hh).expect shift ∧ (signs hh).expect shift ≤ -1 := by
  obtain ⟨ha,hb⟩ := bias_range hh
  rw [expect]
  norm_num [shift]
  constructor <;> linarith

/-- Each new label receives a sign and a fresh uniform translation. -/
def law (V : Type) [Fintype V] [DecidableEq V] (_hh : 3 ≤ h) :
    FinDist (Bool × (V → Bool)) := Avg.joint (signs _hh) uniformCube

end Qatlib.Papers.QAOACSP16.MainResults.Holes
