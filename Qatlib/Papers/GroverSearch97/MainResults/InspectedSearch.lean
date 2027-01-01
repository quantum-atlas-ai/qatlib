/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch97.MainResults.ClassicalComparison
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The classical access budget for a singleton search

An address guessed at an unqueried leaf need not reveal the record at that address.
For the database comparison in [Grover1997], count a hit when the equality oracle
actually answers yes. Count every query up to and including that hit.

With a uniform target, a tree limited to `M` queries can read at most an `M / N`
fraction of targets. This holds even if the limit applies only to successful runs.
A scan of distinct addresses attains the bound. With an unverified guess the same
scan can identify one more target.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroverSearch97.MainResults

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs
open Qatlib.Foundations.PureStateMath

variable {I Y : Type} [DecidableEq I]

/-- Whether an execution asks for the marked record, independently of its final answer. -/
def readsTarget (y : I) : QueryTree I Bool Y → Prop
  | .leaf _ => False
  | .ask q next => q = y ∨ readsTarget y (next (needleOracle y q))

/-- At most `M` targets can be read in `M` queries. Only runs on `S` need to be bounded. -/
theorem bounded_read_card (tree : QueryTree I Bool Y) :
    ∀ (S : Finset I) (M : ℕ), (∀ y ∈ S, readsTarget y tree) →
      (∀ y ∈ S, (run (needleOracle y) tree).2 ≤ M) → S.card ≤ M := by
  induction tree with
  | leaf value =>
    intro S M hit _
    have he := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => hit y hy)
    simp [he]
  | ask q next ih =>
    intro S M hit cost
    cases M with
    | zero =>
      have he : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        simpa [run] using cost y hy
      simp [he]
    | succ M =>
      have hno (y : I) (hy : y ∈ S.erase q) : needleOracle y q = false := by
        simp [needleOracle, Ne.symm (Finset.mem_erase.mp hy).1]
      have htail : (S.erase q).card ≤ M := by
        apply ih false
        · intro y hy
          have h := hit y (Finset.mem_of_mem_erase hy)
          rw [readsTarget, hno y hy] at h
          exact h.resolve_left (Ne.symm (Finset.mem_erase.mp hy).1)
        · intro y hy
          simpa only [run, hno y hy, Nat.succ_le_succ_iff] using
            cost y (Finset.mem_of_mem_erase hy)
      by_cases hq : q ∈ S
      · rw [← Finset.card_erase_add_one hq]
        exact Nat.succ_le_succ htail
      · rw [Finset.erase_eq_of_notMem hq] at htail
        exact htail.trans (Nat.le_succ M)

section Probability

variable [Fintype I]

/-- Uniform probability of actually reading the requested record. -/
noncomputable def readSuccess (tree : QueryTree I Bool Y) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun y => readsTarget y tree)).card : ℝ) / Fintype.card I

/-- The success bound for any finite randomized mixture of adaptive strategies. -/
theorem randomized_read_success_upper {S : Type} [Fintype S] (weight : S → ℝ)
    (tree : S → QueryTree I Bool Y) (M : ℕ)
    (hw : ∀ s, 0 ≤ weight s) (hmass : ∑ s, weight s = 1)
    (hcost : ∀ s y, readsTarget y (tree s) → (run (needleOracle y) (tree s)).2 ≤ M) :
    ∑ s, weight s * readSuccess (tree s) ≤ (M : ℝ) / Fintype.card I := by
  classical
  calc
    _ ≤ ∑ s, weight s * ((M : ℝ) / Fintype.card I) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hw s)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast bounded_read_card (tree s)
        (Finset.univ.filter fun y => readsTarget y (tree s)) M
        (fun _ hy => (Finset.mem_filter.mp hy).2)
        (fun y hy => hcost s y (Finset.mem_filter.mp hy).2)
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

/-- Reading the record with probability at least one half requires a worst-case budget
of at least half the database, even with random coins. See [Grover1997]. -/
theorem classical_half_read_query_lower {S : Type} [Fintype S] (n M : ℕ)
    (weight : S → ℝ) (tree : S → QueryTree (Reg n) Bool Y)
    (hw : ∀ s, 0 ≤ weight s) (hmass : ∑ s, weight s = 1)
    (hcost : ∀ s y, (run (needleOracle y) (tree s)).2 ≤ M)
    (hsuccess : (1 / 2 : ℝ) ≤ ∑ s, weight s * readSuccess (tree s)) :
    (2 ^ n : ℝ) / 2 ≤ M := by
  have h := hsuccess.trans (randomized_read_success_upper weight tree M hw hmass
    (fun s y _ => hcost s y))
  rw [card_reg, Nat.cast_pow, Nat.cast_ofNat] at h
  linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp h]

end Probability

/-- A procedure that rejects the all-negative oracle cannot return a record on a
singleton input without querying it. This also covers verification at the last step. -/
theorem readsTarget_of_return (y : I) (tree : QueryTree I Bool (Option I))
    (hempty : (run (fun _ => false) tree).1 = none)
    (hreturn : (run (needleOracle y) tree).1 = some y) : readsTarget y tree := by
  induction tree with
  | leaf value =>
    simp only [run] at hempty hreturn
    simp [hempty] at hreturn
  | ask q next ih =>
    rw [readsTarget]
    by_cases h : q = y
    · exact Or.inl h
    · have hno : needleOracle y q = false := by simp [needleOracle, h]
      rw [hno]
      exact Or.inr (ih false hempty (by simpa only [run, hno] using hreturn))

/-- Uniform success probability when a leaf can also report failure. -/
noncomputable def checkedSuccess [Fintype I] (tree : QueryTree I Bool (Option I)) : ℝ :=
  ((Finset.univ.filter (fun y => (run (needleOracle y) tree).1 = some y)).card : ℝ) /
    Fintype.card I

/-- A verified answer with probability at least one half requires at least `N / 2`
queries in the worst case. The verifier may reject an input, but it must reject
the empty database. The bound does not charge a second verification implicitly. -/
theorem verified_half_query_lower {S : Type} [Fintype S] (n M : ℕ)
    (weight : S → ℝ) (tree : S → QueryTree (Reg n) Bool (Option (Reg n)))
    (hw : ∀ s, 0 ≤ weight s) (hmass : ∑ s, weight s = 1)
    (hempty : ∀ s, (run (fun _ => false) (tree s)).1 = none)
    (hcost : ∀ s y, (run (needleOracle y) (tree s)).2 ≤ M)
    (hsuccess : (1 / 2 : ℝ) ≤ ∑ s, weight s * checkedSuccess (tree s)) :
    (2 ^ n : ℝ) / 2 ≤ M := by
  classical
  apply classical_half_read_query_lower n M weight tree hw hmass hcost
  apply hsuccess.trans
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (hw s)
  unfold checkedSuccess readSuccess
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    readsTarget_of_return y (tree s) (hempty s) (Finset.mem_filter.mp hy).2⟩

/-- Scan without a fallback guess, explicitly rejecting a list of negative answers. -/
def checkedScan : List I → QueryTree I Bool (Option I)
  | [] => .leaf none
  | x :: xs => .ask x (fun b => if b then .leaf (some x) else checkedScan xs)

/-- The scan rejects the empty database, stops on a positive observation and uses at
most one query per listed record. -/
theorem checkedScan_run (xs : List I) :
    (run (fun _ => false) (checkedScan xs)).1 = none ∧
      ∀ y, (run (needleOracle y) (checkedScan xs)).1 = (if y ∈ xs then some y else none) ∧
        (run (needleOracle y) (checkedScan xs)).2 ≤ xs.length := by
  induction xs with
  | nil => simp [run, checkedScan]
  | cons x xs ih =>
    refine ⟨ih.1, fun y => ?_⟩
    by_cases h : x = y
    · simp [checkedScan, run, needleOracle, h]
    · have hno : needleOracle y x = false := by simp [needleOracle, h]
      simp only [checkedScan, run, hno, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, Ne.symm h, false_or, List.length_cons, Nat.succ_le_succ_iff]
      exact ih.2 y

/-- Every feasible budget attains the verified fraction with an actual rejecting tree. -/
theorem sharp_checked_access [Fintype I] (M : ℕ) (hM : M ≤ Fintype.card I) :
    ∃ tree : QueryTree I Bool (Option I),
      (run (fun _ => false) tree).1 = none ∧
      (∀ y, (run (needleOracle y) tree).2 ≤ M) ∧
      checkedSuccess tree = (M : ℝ) / Fintype.card I := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (show M ≤ (Finset.univ : Finset I).card by simpa)
  have h := checkedScan_run S.toList
  refine ⟨checkedScan S.toList, h.1, fun y => ?_, ?_⟩
  · simpa only [Finset.length_toList, hS] using (h.2 y).2
  · have he : Finset.univ.filter (fun y =>
        (run (needleOracle y) (checkedScan S.toList)).1 = some y) = S := by
      ext y
      simp [(h.2 y).1]
    unfold checkedSuccess
    rw [he, hS]

/-- Scan in the listed order, stopping at the first hit. If all answers were negative,
return a designated guess without making another query. -/
def scanOrGuess (guess : I) : List I → QueryTree I Bool I
  | [] => .leaf guess
  | x :: xs => .ask x (fun b => if b then .leaf x else scanOrGuess guess xs)

/-- On a singleton oracle the scan reads precisely the targets in its list. -/
theorem scanOrGuess_reads (guess y : I) (xs : List I) :
    readsTarget y (scanOrGuess guess xs) ↔ y ∈ xs := by
  induction xs with
  | nil => simp [scanOrGuess, readsTarget]
  | cons x xs ih =>
    by_cases h : x = y
    · simp [scanOrGuess, readsTarget, h]
    · simp [scanOrGuess, readsTarget, needleOracle, h, Ne.symm h, ih]

/-- The returned address is correct for one additional target if the guess was not scanned. -/
theorem scanOrGuess_output (guess y : I) (xs : List I) :
    (run (needleOracle y) (scanOrGuess guess xs)).1 = y ↔ y ∈ xs ∨ y = guess := by
  induction xs with
  | nil => simp [scanOrGuess, run, eq_comm]
  | cons x xs ih =>
    by_cases h : x = y
    · simp [scanOrGuess, run, needleOracle, h]
    · have hno : needleOracle y x = false := by simp [needleOracle, h]
      simp [scanOrGuess, run, hno, Ne.symm h, ih]

/-- The fallback answer costs no query. -/
theorem scanOrGuess_cost (guess y : I) (xs : List I) :
    (run (needleOracle y) (scanOrGuess guess xs)).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scanOrGuess, run]
  | cons x xs ih =>
    simp only [scanOrGuess, run, List.length_cons, Nat.succ_le_succ_iff]
    split
    · exact Nat.zero_le _
    · exact ih

/-- For every budget below the database size a single strategy attains both optimal
uniform probabilities. The extra identified target is exactly the uninspected guess. -/
theorem sharp_classical_access [Fintype I] (M : ℕ) (hM : M < Fintype.card I) :
    ∃ tree : QueryTree I Bool I,
      (∀ y, (run (needleOracle y) tree).2 ≤ M) ∧
      readSuccess tree = (M : ℝ) / Fintype.card I ∧
      needleSuccess tree = ((M : ℝ) + 1) / Fintype.card I := by
  classical
  have h : M < (Finset.univ : Finset I).card := by simpa
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq h.le
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card (hS ▸ h : S.card < _)
  refine ⟨scanOrGuess g S.toList, fun y => ?_, ?_, ?_⟩
  · simpa only [Finset.length_toList, hS] using scanOrGuess_cost g y S.toList
  · have he : Finset.univ.filter (fun y => readsTarget y (scanOrGuess g S.toList)) = S := by
      ext y
      simp [scanOrGuess_reads]
    unfold readSuccess
    rw [he, hS]
  · have he : Finset.univ.filter (fun y =>
        (run (needleOracle y) (scanOrGuess g S.toList)).1 = y) = insert g S := by
      ext y
      simp [scanOrGuess_output, or_comm]
    unfold needleSuccess
    rw [he, Finset.card_insert_of_notMem hg, hS, Nat.cast_add, Nat.cast_one]

/-- For a set of targets which are always inspected, the sum of the actual query
counts is at least the triangular number. Repeated queries are allowed. -/
theorem total_read_cost_lower (tree : QueryTree I Bool Y) :
    ∀ S : Finset I, (∀ y ∈ S, readsTarget y tree) →
      S.card * (S.card + 1) ≤ 2 * ∑ y ∈ S, (run (needleOracle y) tree).2 := by
  induction tree with
  | leaf value =>
    intro S hit
    have he := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => hit y hy)
    simp [he]
  | ask q next ih =>
    intro S hit
    let cost (y : I) := (run (needleOracle y) (next (needleOracle y q))).2
    have hno (y : I) (hy : y ∈ S.erase q) : needleOracle y q = false := by
      simp [needleOracle, Ne.symm (Finset.mem_erase.mp hy).1]
    have htail := ih false (S.erase q) (by
      intro y hy
      have h := hit y (Finset.mem_of_mem_erase hy)
      rw [readsTarget, hno y hy] at h
      exact h.resolve_left (Ne.symm (Finset.mem_erase.mp hy).1))
    have hs : (∑ y ∈ S.erase q, (run (needleOracle y) (next false)).2) ≤ ∑ y ∈ S, cost y := by
      calc
        _ = ∑ y ∈ S.erase q, cost y := Finset.sum_congr rfl fun y hy => by
          simp only [cost, hno y hy]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    change S.card * (S.card + 1) ≤ 2 * ∑ y ∈ S, (cost y + 1)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    by_cases hq : q ∈ S
    · rw [← Finset.card_erase_add_one hq]
      nlinarith
    · rw [Finset.erase_eq_of_notMem hq] at htail hs
      nlinarith

/-- In a scan without replacement each position contributes its one-based index. -/
theorem scanOrGuess_total_cost (g : I) (xs : List I) (h : xs.Nodup) :
    2 * (∑ y ∈ xs.toFinset, (run (needleOracle y) (scanOrGuess g xs)).2) =
      xs.length * (xs.length + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    have hhit : (run (needleOracle x) (scanOrGuess g (x :: xs))).2 = 1 := by
      simp [scanOrGuess, run, needleOracle]
    have hrest : (∑ y ∈ xs.toFinset, (run (needleOracle y) (scanOrGuess g (x :: xs))).2) =
        ∑ y ∈ xs.toFinset, ((run (needleOracle y) (scanOrGuess g xs)).2 + 1) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hne : x ≠ y := fun he => hx (he.symm ▸ List.mem_toFinset.mp hy)
      simp [scanOrGuess, run, needleOracle, hne]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hx), hhit, hrest,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      List.toFinset_card_of_nodup hxs, List.length_cons]
    nlinarith [ih hxs]

/-- For a uniform target, the optimal mean cost of **always** finding the record
is `(N + 1) / 2` when the successful access is included. This differs from the
worst-case budget giving a one-half chance of reading it. -/
theorem optimal_mean_read_cost [Fintype I] (g : I) :
    let mean (tree : QueryTree I Bool I) :=
      ((∑ y, (run (needleOracle y) tree).2 : ℕ) : ℝ) / Fintype.card I
    let scan := scanOrGuess g (Finset.univ : Finset I).toList
    (∀ y, readsTarget y scan) ∧ mean scan = ((Fintype.card I : ℝ) + 1) / 2 ∧
      ∀ tree, (∀ y, readsTarget y tree) → mean scan ≤ mean tree := by
  classical
  intro mean scan
  have hscan : 2 * (∑ y, (run (needleOracle y) scan).2) =
      Fintype.card I * (Fintype.card I + 1) := by
    simpa only [scan, Finset.toList_toFinset, Finset.length_toList, Finset.card_univ] using
      scanOrGuess_total_cost g (Finset.univ : Finset I).toList (Finset.nodup_toList _)
  refine ⟨fun y => by simp [scan, scanOrGuess_reads], ?_, ?_⟩
  · have hpos : (0 : ℝ) < Fintype.card I := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨g⟩
    have h : 2 * ((∑ y, (run (needleOracle y) scan).2 : ℕ) : ℝ) =
        (Fintype.card I : ℝ) * (Fintype.card I + 1) := by exact_mod_cast hscan
    apply (div_eq_iff hpos.ne').mpr
    linarith
  · intro tree ht
    have hl := total_read_cost_lower tree Finset.univ (fun y _ => ht y)
    rw [Finset.card_univ] at hl
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Nat.le_of_mul_le_mul_left (hscan.le.trans hl) (by decide))

end Qatlib.Papers.GroverSearch97.MainResults
