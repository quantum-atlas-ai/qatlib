/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Ensemble

@[expose] public section

/-!
# The measured word for each sampled gap, with independent input preparations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Pair

open Word Modes Profile
open Real (pi sqrt sin cos)
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements

variable {d : ℝ}
open Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials
open Finset

variable {I : Type} [Fintype I]
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Matrix

/-- The only two possible lengths of the second experiment. -/
def gap (d : ℝ) (b : Bool) : ℕ := lower (rate d) + if b then 1 else 0

/-- Maximum phase-query and verification allowance for a pair. Assign
the price of a classical label check in the same chosen units. -/
def allowance (d : ℝ) (t check : ℕ) : ℕ := 2*t + lower (rate d) + 1 + 2*check

/-- Each execution pays for both forward words, their preparation and
their optional verification. Early exit can only reduce the allowance. -/
theorem ledger [DecidableEq I] (A B C : Matrix I I ℂ) (s : I) (β d : ℝ)
    (t check : ℕ) (b : Bool) :
    let j := gap d b
    let x := program B A s β t
    let y := program C A s β (t+j)
    QueryCount x + QueryCount y = 2*t+j ∧
    GateCount x + GateCount y = 3*(2*t+j)+2 ∧
    QueryCount x + QueryCount y + 2*check ≤ allowance d t check := by
  dsimp only
  simp only [program,QueryCount,GateCount,queryCount_repeatCircuit,gateCount_repeatCircuit]
  simp only [iteration,QueryCount,GateCount]
  unfold allowance gap
  split <;> omega

/-- At small marked reference weights, the actual repeated schedule has
a phase-query cost of order 1/√w at any fixed nontrivial matching phase. -/
theorem schedule {β w : ℝ} (hw : 0 < w) (hu : w ≤ 1/2) (hs : 0 < sin (β/2))
    (t check : ℕ) :
    (allowance (ω β β w) t check : ℝ) ≤
      2*t + pi / (4*sin (β/2)*sqrt w) + 1 + 2*check := by
  have hl : w < 1 := by linarith
  have hω : ω β β w ≤ pi/2 := by
    have ho := Equal.cosine_eq β hw.le hl.le
    have hz : 0 ≤ cos (ω β β w) := by
      linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos β) hw.le]
    by_contra! h
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ pi/2)
      (Real.arccos_le_pi _) h
    rw [Real.cos_pi_div_two] at hh
    exact (not_lt.mpr hz) hh
  have hf : 4*sin (β/2)*sqrt w ≤ rate (ω β β w) := by
    rw [rate,ite_eq_left hω]
    linarith only [(Equal.frequency hw.le hl.le hs.le).1]
  have hp : 0 < 4*sin (β/2)*sqrt w := by positivity
  have hg : (lower (rate (ω β β w)):ℝ) ≤ pi/(4*sin (β/2)*sqrt w) := by
    have hd := hp.trans_le hf
    exact (Nat.floor_le (div_nonneg Real.pi_pos.le hd.le)).trans
      (div_le_div_of_nonneg_left Real.pi_pos.le hp hf)
  unfold allowance
  push_cast
  linarith

end Qatlib.Papers.RecurGrover00.MainResults.Pair
