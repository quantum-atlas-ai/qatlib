/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch96.MainResults.MultiplicityBands
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.NoMarkDecision.VerifiedWindow
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A finite one-sided search by multiplicity bands

A run either stops at a verified address or exhausts the bands without finding
one. Its probability includes the iteration counts drawn on all failed attempts.
A pass over a nontrivial `2^n`-element register uses at most `n` trials and
fewer than `6 √(2^n)` Boolean oracle calls. Each final verification is charged.
For the singleton database the only trial is a direct verification.

The band proposal is from [Grover1996], Section 8.3(i). The choice of windows
and the constants here instantiate it using the randomized search experiment
of [BoyerEtAl1998]. Neither the cost of preparing the uniform states nor
the cost of drawing random iteration counts is included in the query budget.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroverSearch96.MainResults

open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.SearchStopping.UnknownCount
open Qatlib.Concepts.SearchStopping.NoMarkDecision
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- All possible first-hit records on the left and the exhausted histories on the right. -/
abbrev BandTrace (n : ℕ) :=
  (Σ j : Fin (max n 1), TerminalStage (Reg n) bandWidth j.val) ⊕
    TrialHistory bandWidth (max n 1)

/-- The probability of the trace, including the random choice at each trial. -/
noncomputable def bandMass {n : ℕ} (A : Finset (Reg n)) : BandTrace n → ℝ
  | .inl ⟨j, x⟩ => TerminalStageMass A bandWidth j.val x
  | .inr h => FailureHistoryMass A bandWidth (max n 1) h

/-- Return the first verified address, or report that no verification succeeded. -/
def bandOutput {n : ℕ} : BandTrace n → Option (Reg n)
  | .inl ⟨_, x⟩ => some x.2.2
  | .inr _ => none

/-- Number of attempts, including the successful attempt when present. -/
def bandAttempts {n : ℕ} : BandTrace n → ℕ
  | .inl ⟨j, _⟩ => j.val + 1
  | .inr _ => max n 1

/-- Boolean queries of the actual search and verification circuits in one attempt. -/
noncomputable def checkedBandCost (n u : ℕ) : ℕ :=
  QueryCount (LiftCircuit (SearchCircuit (Reg n) u)) +
    QueryCount ([Step.query] : Circuit (Reg n × Bool))

/-- The number of calls made by all attempts on a particular history. -/
noncomputable def bandQueries {n : ℕ} : BandTrace n → ℕ
  | .inl ⟨j, x⟩ =>
    (∑ k : Fin j.val, checkedBandCost n (x.1 k).val) + checkedBandCost n x.2.1.val
  | .inr h => ∑ k : Fin (max n 1), checkedBandCost n (h k).val

/-- The stopped law has total mass one. Every positive-mass success returns
a member of the actual marked set. -/
theorem band_law {n : ℕ} (A : Finset (Reg n)) :
    (∑ x : BandTrace n, bandMass A x) = 1 ∧
    ∀ x : BandTrace n, 0 ≤ bandMass A x ∧
      ∀ y, bandOutput x = some y → y ∉ A → bandMass A x = 0 := by
  have hs := search_terminal_stage_law Fintype.card_pos A bandWidth bandWidth_pos
  have hf := search_failure_history_law Fintype.card_pos A bandWidth bandWidth_pos (max n 1)
  constructor
  · rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [bandMass, (hs _).2, hf.2]
    rw [Fin.sum_univ_eq_sum_range (RetryFirstSuccess A bandWidth)]
    exact (search_retry_prefix Fintype.card_pos A bandWidth bandWidth_pos (max n 1)).2.2.1
  · rintro (⟨j,x⟩ | h)
    · refine ⟨((hs j.val).1 x).1, ?_⟩
      intro y hy
      have he : x.2.2 = y := Option.some.inj hy
      subst y
      exact ((hs j.val).1 x).2
    · exact ⟨hf.1 h, fun _ he => by cases he⟩

/-- Summing the failed traces gives exactly the product of the per-band failures. -/
theorem band_miss_probability {n : ℕ} (A : Finset (Reg n)) :
    (∑ x : BandTrace n, if bandOutput x = none then bandMass A x else 0) =
      RetryReach A bandWidth (max n 1) := by
  rw [Fintype.sum_sum_type]
  simp [bandOutput, bandMass,
    (search_failure_history_law Fintype.card_pos A bandWidth bandWidth_pos (max n 1)).2]

/-- No false positives and at most one-half probability of missing a nonempty set.
This includes the single-address database. -/
theorem checked_band_decision {n : ℕ} (A : Finset (Reg n)) :
    let miss := ∑ x : BandTrace n, if bandOutput x = none then bandMass A x else 0
    (A = ∅ → miss = 1) ∧ (A.Nonempty → miss ≤ 1 / 2) := by
  dsimp only
  rw [band_miss_probability]
  by_cases hn : 0 < n
  · rw [max_eq_left hn]
    exact band_pass_failure n hn A
  · have he : n = 0 := by omega
    subst n
    refine ⟨fun h => by rw [h]; exact
      (search_empty_live Fintype.card_pos bandWidth bandWidth_pos _).1, ?_⟩
    intro ha
    have hcard : A.card = Fintype.card (Reg 0) := by
      have hu := Finset.card_le_univ A
      have hl := Finset.card_pos.mpr ha
      rw [card_reg, pow_zero] at hu ⊢
      omega
    rw [(Finset.card_eq_iff_eq_univ A).mp hcard]
    change RetryReach (Finset.univ : Finset (Reg 0)) bandWidth 1 ≤ _
    rw [RetryReach, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      bandWidth, (search_univ_failure Fintype.card_pos 1 (by decide)).2]
    norm_num

private theorem scale_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (bandScale j : ℝ)) + 3 ≤ 3 * Real.sqrt (2 ^ n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    norm_num [bandScale]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  | more n ih _ =>
    have hstep (i : ℕ) : (bandScale (2 + i) : ℝ) = 2 * (bandScale i : ℝ) := by
      simp only [bandScale, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (2 + i + 1) / 2 = (i + 1) / 2 + 1 by omega, pow_succ, mul_comm]
    have htwo : (∑ j ∈ Finset.range 2, (bandScale j : ℝ)) = 3 := by
      norm_num [Finset.sum_range_succ, bandScale]
    rw [Nat.add_comm n 2, Finset.sum_range_add, htwo, pow_add,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    simp_rw [hstep]
    rw [← Finset.mul_sum]
    linarith

/-- The sum of the window widths covers even the path that checks every band. -/
theorem band_width_sum (n : ℕ) :
    ((∑ j ∈ Finset.range (max n 1), bandWidth j : ℕ) : ℝ) < 6 * Real.sqrt (2 ^ n : ℝ) := by
  rcases n with _ | n
  · norm_num [bandWidth]
  · rw [max_eq_left (Nat.succ_pos n)]
    push_cast
    have h (j : ℕ) : (bandWidth j : ℝ) ≤ 2 * bandScale j := by
      cases j <;> norm_num [bandWidth, bandScale]
    apply (Finset.sum_le_sum (s := Finset.range (n + 1)) (fun j _ => h j)).trans_lt
    rw [← Finset.mul_sum]
    linarith [scale_sum (n + 1)]

private theorem history_cost (n r : ℕ) (h : TrialHistory bandWidth r) :
    (∑ k : Fin r, checkedBandCost n (h k).val) ≤ ∑ k ∈ Finset.range r, bandWidth k := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro k _
  rw [checkedBandCost, verified_trial_queries Fintype.card_pos (fun _ => false)]
  exact (h k).isLt

/-- Both the first-hit and the exhausted branch fit the query budget. At positive
width the trial bound is exactly the base-two logarithm of the database size. -/
theorem band_trace_cost {n : ℕ} (x : BandTrace n) :
    bandAttempts x ≤ max (Nat.log 2 (Fintype.card (Reg n))) 1 ∧
      (bandQueries x : ℝ) < 6 * Real.sqrt (2 ^ n : ℝ) := by
  rw [card_reg, Nat.log_pow (by decide : 1 < 2)]
  have hcost : bandQueries x ≤ ∑ j ∈ Finset.range (max n 1), bandWidth j := by
    rcases x with ⟨j, x⟩ | h
    · apply le_trans _ (Finset.sum_le_sum_of_subset
        (Finset.range_mono (show j.val + 1 ≤ max n 1 from j.isLt)))
      rw [Finset.sum_range_succ, bandQueries]
      apply Nat.add_le_add (history_cost n j.val x.1)
      rw [checkedBandCost, verified_trial_queries Fintype.card_pos (fun _ => false)]
      exact x.2.1.isLt
    · exact history_cost n _ h
  refine ⟨?_, (Nat.cast_le.mpr hcost).trans_lt (band_width_sum n)⟩
  rcases x with ⟨j, _⟩ | _
  · exact j.isLt
  · exact le_rfl

/-- With independent passes the probability of seeing no verified answer is
the product of the single-pass probabilities. The product measure is over
the actual stopped histories, including every choice of an iteration count. -/
theorem repeated_band_decision {n : ℕ} (A : Finset (Reg n)) (r : ℕ) :
    let mass (xs : Fin r → BandTrace n) := ∏ i, bandMass A (xs i)
    let miss := ∑ xs, if ∀ i, bandOutput (xs i) = none then mass xs else 0
    (∑ xs, mass xs) = 1 ∧
      (A = ∅ → miss = 1) ∧ (A.Nonempty → miss ≤ (1 / 2 : ℝ) ^ r) := by
  classical
  intro mass miss
  let p := ∑ x : BandTrace n, if bandOutput x = none then bandMass A x else 0
  have hp : 0 ≤ p := by
    apply Finset.sum_nonneg
    intro x _
    split
    · exact ((band_law A).2 x).1
    · exact le_rfl
  have he : miss = p ^ r := by
    calc
      _ = ∑ xs : Fin r → BandTrace n,
          ∏ i, if bandOutput (xs i) = none then bandMass A (xs i) else 0 := by
        apply Finset.sum_congr rfl
        intro xs _
        by_cases h : ∀ i, bandOutput (xs i) = none
        · simp [h, mass]
        · rw [ite_eq_right h]
          obtain ⟨i, hi⟩ := not_forall.mp h
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
      _ = _ := by
        rw [← Fintype.prod_sum (fun _ : Fin r => fun x : BandTrace n =>
          if bandOutput x = none then bandMass A x else 0)]
        simp [p]
  rw [he]
  refine ⟨?_, fun ha => ?_, fun ha => pow_le_pow_left₀ hp ((checked_band_decision A).2 ha) r⟩
  · unfold mass
    rw [← Fintype.prod_sum (fun _ : Fin r => bandMass A)]
    simp [(band_law A).1]
  · have hp' : p = 1 := (checked_band_decision A).1 ha
    rw [hp', one_pow]

/-- Every list of `r` complete runs meets the sum of the individual worst-case
budgets. The count is independent of the number of marked addresses. -/
theorem repeated_band_cost {n r : ℕ} (xs : Fin r → BandTrace n) :
    (∑ i, bandAttempts (xs i)) ≤ r * max n 1 ∧
    (∑ i, (bandQueries (xs i) : ℝ)) ≤ r * (6 * Real.sqrt (2 ^ n : ℝ)) := by
  have h := fun i => band_trace_cost (xs i)
  simp only [card_reg, Nat.log_pow (by decide : 1 < 2)] at h
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2.le)

end Qatlib.Papers.GroverSearch96.MainResults
