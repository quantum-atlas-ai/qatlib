/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Signal
public import Qatlib.Papers.GroverArbAmp98.MainResults.TrialCost

@[expose] public section

/-!
# Restart costs and failure tails, with explicit positive-success conditions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Pair

open Word Modes Profile
open Real (pi sqrt sin cos)
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements

variable {d : ℝ}
open Qatlib.Concepts.SearchStopping.RestartLaw
open Qatlib.Papers.GroverArbAmp98.MainResults.TrialCost
open Filter Topology

/-- Conditional on a chosen repeated time with positive success, first hit
has total mass one, mean running cost c/p and a vanishing failure tail. -/
theorem geometric {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) (c : ℝ) :
    HasSum (fun n : ℕ => (1-p)^n * p) 1 ∧ expected p c = c/p ∧
    Tendsto (fun n : ℕ => (1-p)^n) atTop (𝓝 0) := by
  have hn : 0 ≤ 1-p := by linarith
  have hr : 1-p < 1 := by linarith
  have hh := (hasSum_geometric_of_lt_one hn hr).mul_right p
  rw [sub_sub_cancel,inv_mul_cancel₀ hp.ne'] at hh
  exact ⟨hh,geometric_restart_expectation p c hp hu,tendsto_pow_atTop_nhds_zero_of_lt_one hn hr⟩

/-- At zero success there is no finite first hit. In particular an empty
event must not be given an apparent zero retry cost by division in ℝ. -/
theorem never (n : ℕ) : (1-(0:ℝ))^n = 1 ∧ (1-(0:ℝ))^n * 0 = 0 := by simp

/-- The factor four is a repetition comparison for pairs of independent
experiments. The quantitative price c per pair is kept separate. -/
theorem four {p P : ℝ} (hP : 0 < P) (h : P/2 ≤ p) (hu : p ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    0 < p ∧ HasSum (fun n : ℕ => (1-p)^n * p) 1 ∧
      expected p 2 ≤ 4/P ∧ expected p c ≤ 2*c/P ∧
      (∀ n : ℕ, (1-p)^n ≤ (1-P/2)^n) ∧ Tendsto (fun n : ℕ => (1-p)^n) atTop (𝓝 0) := by
  have hp := (half_pos hP).trans_le h
  obtain ⟨hl,he,ht⟩ := geometric hp hu c
  refine ⟨hp,hl,?_,?_,fun n => pow_le_pow_left₀ (by linarith) (by linarith) n,ht⟩
  · rw [(geometric hp hu 2).2.1,div_le_div_iff₀ hp hP]
    linarith
  · rw [he,div_le_div_iff₀ hp hP]
    linarith only [mul_le_mul_of_nonneg_left h hc]

end Qatlib.Papers.RecurGrover00.MainResults.Pair
