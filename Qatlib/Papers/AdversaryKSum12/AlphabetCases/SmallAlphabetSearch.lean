/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversaryKSum12.AlphabetCases.CappedMultiplicity
public import Qatlib.Papers.AdversaryKSum12.AlphabetCases.CappedSearch
public import Qatlib.Papers.AdversaryKSum12.AlphabetCases.OccurrenceOracle
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# The bounded-error small-alphabet k-sum algorithm

[BelovsSpalek2012], §1, searches for up to k occurrences of each group symbol and
uses the retained multiplicities to decide the target sum. Every threshold test below
ranges over a finite table. The query receipt sums the prefixes actually executed,
including verification, and charges two forward group lookups per Boolean query.
-/

@[expose] public section

set_option autoImplicit false
open Qatlib.Papers.AdversaryKSum12.ArrayWitness
open Qatlib.Concepts.SearchStopping.NoMarkDecision

open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin Qatlib.Concepts.QueryComplexity.AdaptiveQuery

namespace Qatlib.Papers.AdversaryKSum12.AlphabetCases

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Decide the target sum from the recorded multiplicities by enumerating bounded counts. -/
def tableDecision (k : ℕ) (caps : G → ℕ) (t : G) : Bool :=
  decide (∃ c : G → Fin (k+1), (∑ g, (c g).val) = k ∧ (∑ g, (c g).val • g) = t ∧
    ∀ g, (c g).val ≤ caps g)

/-- With the correct capped multiplicities, finite postprocessing gives the original
distinct-index k-sum decision. -/
theorem tableDecision_correct {n : ℕ} (k : ℕ) (x : Fin n → G) (t : G) :
    tableDecision k (fun g => min k ((Finset.univ.filter fun i => x i = g).card)) t = true ↔
      KSumProblem t k x := by
  rw [tableDecision, decide_eq_true_eq, kSum_iff_capped_counts]
  constructor
  · rintro ⟨c, hc, ht, hb⟩
    exact ⟨fun g => (c g).val, hc, ht, hb⟩
  · rintro ⟨c, hc, ht, hb⟩
    exact ⟨fun g => ⟨c g, Nat.lt_succ_of_le ((hb g).trans (min_le_left _ _))⟩, hc, ht, hb⟩

/-- Total input-query cost of a full trajectory, including the terminal verification in
each Grover attempt; a successful attempt suppresses later attempts in its search stage. -/
def scanQueries {n k m r : ℕ}
    (trials : G → Fin k → Fin r → Fin m × Option (Fin n)) : ℕ :=
  ∑ g, ∑ s, 2 * (runTrials (trials g s)).2

/-- For an actual input and a retained set, the compiled circuit agrees exactly with the
Boolean oracle used in the probability law at that stage. -/
theorem compiled_remaining_search {n : ℕ} (x : Fin n → G) (seen : Finset (Fin n)) (g : G)
    (c : Circuit (Fin n × Bool)) (ψ : QState (Fin n × Bool)) :
    Run (AddOracle (fun p : Fin n × Bool => x p.1)) (occurrenceCircuit seen g c)
      (TensorState ψ (Ket 0)) = TensorState
        (Run (BitOracleOn (remainingMark (Finset.univ.filter fun i => x i = g) seen)) c ψ) (Ket 0) := by
  rw [(occurrenceCircuit_simulates x seen g c ψ).2]
  congr 3
  funext i
  simp [remainingMark, and_comm]

/-- Input-query charges obtained from the compiled search and verification circuits,
stopping at the first successful verification within one stage. -/
noncomputable def compiledStageCost {n m : ℕ} (seen : Finset (Fin n)) (g : G) :
    {r : ℕ} → (Fin r → Fin m × Option (Fin n)) → ℕ
  | 0, _ => 0
  | r+1, history =>
    let cost := QueryCount (occurrenceCircuit seen g (LiftCircuit (SearchCircuit (Fin n) (history 0).1.val))) +
      QueryCount (occurrenceCircuit seen g [.query])
    match (history 0).2 with
    | some _ => cost
    | none => cost + compiledStageCost (r := r) seen g (fun s => history s.succ)

/-- Each charged prefix contains exactly two input queries per Boolean query in its
verified Grover execution, for arbitrary histories of sampled window lengths and outputs. -/
theorem compiledStageCost_eq {n m r : ℕ} (hn : 0 < n) (x : Fin n → G) (seen : Finset (Fin n))
    (g : G) (history : Fin r → Fin m × Option (Fin n)) :
    compiledStageCost seen g history = 2 * (runTrials history).2 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let j := (history 0).1.val
    let search := LiftCircuit (SearchCircuit (Fin n) j)
    let verify : Circuit (Fin n × Bool) := [.query]
    have hq := verified_trial_queries (I := Fin n) (by simpa using hn)
      (remainingMark (Finset.univ.filter fun i => x i = g) seen) j
    have hc : QueryCount (occurrenceCircuit seen g search) + QueryCount (occurrenceCircuit seen g verify)
        = 2 * (j+1) := by
      rw [(occurrenceCircuit_simulates x seen g search 0).1,
        (occurrenceCircuit_simulates x seen g verify 0).1, ← Nat.mul_add]
      exact congrArg (2 * ·) hq
    cases h : (history 0).2 with
    | none =>
      simp only [compiledStageCost, runTrials, h, ih]
      dsimp only [search, verify, j] at hc
      omega
    | some i => simpa only [compiledStageCost, runTrials, h] using hc

/-- Counting the native circuits on the actual retained sets at each stage recovers the
trajectory receipt used in the total bound. -/
theorem scanQueries_eq_compiled {n k m r : ℕ} (hn : 0 < n) (x : Fin n → G)
    (sets : G → Fin k → Finset (Fin n))
    (history : G → Fin k → Fin r → Fin m × Option (Fin n)) :
    (∑ g, ∑ s, compiledStageCost (sets g s) g (history g s)) = scanQueries history := by
  simp only [compiledStageCost_eq hn x, scanQueries]

omit [DecidableEq G] [AddCommGroup G] in
/-- Every trajectory costs at most two input queries per reserved Boolean query. -/
theorem scanQueries_le {n k m r : ℕ}
    (trials : G → Fin k → Fin r → Fin m × Option (Fin n)) :
    scanQueries trials ≤ 2 * (k * Fintype.card G) * (r*m) := by
  calc
    _ ≤ ∑ _g : G, ∑ _s : Fin k, 2 * (r*m) :=
      Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul_left 2 (run_trials_cost_le (trials g s))
    _ = _ := by simp; ring

/-- A repetition count depending only on the tuple size and the alphabet gives success
at least two thirds on every nonempty input length and every target. Every trajectory
of that same search has input-query cost bounded by a fixed constant times √n. -/
theorem small_alphabet_query_bound (k : ℕ) :
    ∃ reps : ℕ, ∀ (n : ℕ) (_ : 0 < n) (x : Fin n → G) (t : G),
      let m := windowWidth n
      let b := reps * m
      (∀ (sets : G → Fin k → Finset (Fin n))
        (trials : G → Fin k → Fin reps → Fin m × Option (Fin n)),
        ((∑ g, ∑ s, compiledStageCost (sets g s) g (trials g s)) : ℕ) ≤ 4 * (reps * k * Fintype.card G : ℕ) * Real.sqrt n) ∧
      (2/3 : ℝ) ≤ ∑ out : G → Finset (Fin n),
        open Classical in if (tableDecision k (fun g => (out g).card) t = true ↔ KSumProblem t k x)
        then symbolScanMass x b k out else 0 := by
  classical
  let stages := k * Fintype.card G
  obtain ⟨reps, hr⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / (3 * ((stages : ℝ) + 1)) by positivity) (by norm_num : (3/4 : ℝ) < 1)
  refine ⟨reps, ?_⟩
  intro n hn x t
  dsimp only
  have hI : 0 < Fintype.card (Fin n) := by simpa using hn
  have hwidth := (window_width_bounds n).2
  have hsqrt : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  constructor
  · intro sets trials
    rw [scanQueries_eq_compiled hn x sets trials]
    have hraw := scanQueries_le trials
    have hcast : (scanQueries trials : ℝ) ≤
        2 * ((k : ℝ) * (Fintype.card G : ℝ)) * ((reps : ℝ) * windowWidth n) := by exact_mod_cast hraw
    push_cast
    calc
      _ ≤ _ := hcast
      _ ≤ 2 * ((k : ℝ) * Fintype.card G) * (reps * (2 * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = _ := by ring
  · let η := (3/4 : ℝ)^reps
    have hsmall : 3 * ((stages : ℝ)+1) * η < 1 := by
      have := (lt_div_iff₀ (by positivity)).mp hr
      linarith
    have hη : 0 ≤ η := by positivity
    have hη1 : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hber := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η by linarith) stages
    have hp : 2/3 ≤ (1-η)^stages := by
      rw [←sub_eq_add_neg] at hber
      nlinarith [hber]
    have hcap := symbolScan_capped x hI (reps * windowWidth n) k
    have htr : budgetTrials (Fin n) (reps * windowWidth n) = reps := by
      simp [budgetTrials, Nat.mul_div_cancel _ (Nat.succ_pos n.sqrt), windowWidth]
    rw [htr] at hcap
    apply (hp.trans hcap).trans
    apply Finset.sum_le_sum
    intro out _
    by_cases hall : ∀ g, (out g).card = min k ((Finset.univ.filter fun i => x i = g).card)
    · have hv := tableDecision_correct k x t
      simp only [← hall] at hv
      rw [ite_eq_left hall, ite_eq_left hv]
    · rw [ite_eq_right hall]
      split_ifs
      · exact symbolScan_nonneg x hI _ _ _
      · exact le_rfl

end Qatlib.Papers.AdversaryKSum12.AlphabetCases
