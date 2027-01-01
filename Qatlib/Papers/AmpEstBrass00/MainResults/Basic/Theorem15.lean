/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Basic.Execution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform form of Theorem 15 with a capped zero test
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Basic

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N M k : ℕ}

variable {ε : ℝ}

theorem execution_valid (e : 0 < ε) (u : ε ≤ 1) (r : Trace N)
    {m : ℕ} (h : m ∈ execution ε r) : 2 ≤ m := by
  have hg (l : Fin (basicApproxCountLoopCap N)) : 2 ≤ 2 * 2^l.val :=
    Nat.le_mul_of_pos_right _ (by positivity)
  simp only [execution] at h
  split at h
  · rw [List.mem_append,mem_recordGrids_iff] at h
    rcases h with ((h|⟨l,_,h⟩)|h)
    · rw [h]
      exact valid N
    · rw [h]
      exact hg l
    · split at h
      · simp at h
      · rw [List.mem_singleton] at h
        rw [h]
        exact final_valid e u r.1
  · rw [basicApproxCount_executedGrids_eq,mem_recordGrids_iff] at h
    rcases h with h|⟨l,_,h⟩
    · rw [h]
      exact final_valid e u r.1
    · rw [h]
      exact hg l

theorem oracle_ledger (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1) :
    JointRecordOracleCostTransport (joint hN S).prob (execution ε)
      (fun r => (execution ε r).sum) :=
  jointRecordOracleCostTransport_of_one_le _ _ _
    (fun r _ h => le_trans (by decide : 1 ≤ 2) (execution_valid e u r h)) (fun _ => rfl)

/-- The uniform cost target with the zero-input exception. -/
def size (N t : ℕ) (ε : ℝ) : ℝ :=
  if t = 0 then sqrt N else 1/ε * sqrt ((N:ℝ)/t)

theorem uniform_cost (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1) :
    4 * size N S.card ε ≤ checkedCost hN S ε ∧
    checkedCost hN S ε ≤ 4000 * size N S.card ε := by
  rcases Nat.eq_zero_or_pos S.card with h|h
  · rw [size,ite_eq_left h,card_eq_zero.mp h]
    obtain ⟨hl,hu⟩ := empty_scale hN ε
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩
  rw [size,ite_eq_right h.ne']
  obtain ⟨hl,hu⟩ := nonempty_compare hN S h e u
  obtain ⟨h₁,h₂⟩ := (bhmt_basic_approx_count_expected_cost N S hN ε e u).2 h
  constructor
  · apply le_trans _ ((mul_le_mul_of_nonneg_left h₁
      (by norm_num : (0:ℝ) ≤ 15/16)).trans hl)
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) (by positivity))
      (by positivity)
  · apply hu.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans _)
    exact le_of_eq (by ring)

/-- The extra call is made only at the cap, and the costly final readout
is omitted after a zero test. Both constants are independent of ε. -/
theorem theorem15_checked (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1) :
    2/3 < (joint hN S).expect (readChance hN S e u) ∧
    (S.card = 0 → (joint hN S).expect (readChance hN S e u) = 1) ∧
    4 * size N S.card ε ≤ (joint hN S).expect (fun r => ((execution ε r).sum:ℝ)) ∧
    (joint hN S).expect (fun r => ((execution ε r).sum:ℝ)) ≤ 4000 * size N S.card ε := by
  rw [read_average,price_average]
  refine ⟨?_,?_,uniform_cost hN S e u⟩
  · rcases Nat.eq_zero_or_pos S.card with h|h
    · rw [card_eq_zero.mp h,earlier_zero]
      norm_num
    · exact guarded_success hN S h e u
  · intro h
    rw [card_eq_zero.mp h,earlier_zero]

end Qatlib.Papers.AmpEstBrass00.MainResults.Basic
