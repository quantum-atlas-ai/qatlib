/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExactSimon97.MainResults.CertifiedStopping
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Incremental binary elimination at a certified Simon stopping time

Each new row updates the same GF(2) echelon table. The verification checks use its kernel basis
and charge back substitution at every visited prefix, including the empty prefix. The priced
ledger counts sample and verification oracle calls separately, along with Hadamards, Boolean
elimination operations, and output-label comparisons. The oracle and comparison gate prices
specify the chosen implementation model. See [BrassardHoyer1997], Propositions 1–2 and
Theorem 3 ([source](https://arxiv.org/abs/quant-ph/9704027v1)).
-/

@[expose] public section

namespace Qatlib.Papers.ExactSimon97.StoppingCost

open Qatlib.Papers.ExactSimon97.CertifiedStopping
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.ExactSimon97.MainResults
open scoped BigOperators

/-- Appending rows continues the same GF(2) table and counters from the first prefix. -/
theorem echelon_run_append {n : ℕ} (rows more : List (Reg n)) :
    booleanEchelonRun (rows ++ more) = more.foldl booleanInsertRow (booleanEchelonRun rows) := by
  simp only [booleanEchelonRun, booleanEchelonContinue, List.foldl_append]

/-- Check the candidate generators in the current echelon table against the label at zero. -/
def certifiesTable {n : ℕ} {R : Type} [DecidableEq R] (f : BooleanVec n → R)
    (table : BooleanEchelonResult n) : Bool :=
  let zeroLabel := f 0
  ((booleanKernelBasis table.pivots).map fun v => f (regBooleanEquiv n v)).all
    fun label => decide (label = zeroLabel)

private theorem certifies_table_eq {n : ℕ} {R : Type} [DecidableEq R] (f : BooleanVec n → R)
    (rows : List (Reg n)) : certifiesTable f (booleanEchelonRun rows) = certifies f rows := by
  simp [certifiesTable, certifies, verificationInputs, candidateBasis, List.map_map]
  rfl

/-- Check the current prefix, inserting the next row only when the check has failed. -/
def incrementalStopFrom {n : ℕ} {R : Type} [DecidableEq R] (f : BooleanVec n → R) :
    BooleanEchelonResult n → ℕ → List (Reg n) → Option ℕ
  | table, k, [] => if certifiesTable f table then some k else none
  | table, k, row :: rows =>
    if certifiesTable f table then some k
    else incrementalStopFrom f (booleanInsertRow table row) (k + 1) rows

/-- Execute the certificate checks with one echelon update per observed row. -/
def incrementalStop {n : ℕ} {R : Type} [DecidableEq R] (f : BooleanVec n → R)
    (rows : List (Reg n)) : Option ℕ := incrementalStopFrom f (booleanEchelonRun []) 0 rows

private theorem incremental_stop_from_eq {n : ℕ} {R : Type} [DecidableEq R] (f : BooleanVec n → R)
    (seen rows : List (Reg n)) :
    incrementalStopFrom f (booleanEchelonRun seen) seen.length rows =
      (List.range' seen.length (rows.length + 1)).find?
        (fun k => certifies f ((seen ++ rows).take k)) := by
  induction rows generalizing seen with
  | nil =>
    simp [incrementalStopFrom, List.range'_succ, certifies_table_eq]
  | cons row rows ih =>
    have h := ih (seen ++ [row])
    rw [echelon_run_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, List.append_assoc, List.singleton_append] at h
    rw [incrementalStopFrom, List.length_cons, List.range'_succ, List.find?_cons,
      List.take_left, certifies_table_eq, h]
    all_goals cases certifies f seen <;> rfl

/-- Reusing the echelon table preserves the first successful certificate, including at zero. -/
theorem incremental_stop_eq {n : ℕ} {R : Type} [DecidableEq R] (f : BooleanVec n → R)
    (rows : List (Reg n)) : incrementalStop f rows = certifiedStop f rows := by
  simpa [incrementalStop, certifiedStop, List.range_eq_range'] using
    incremental_stop_from_eq f [] rows

/-- The bit-operation bound for inserting and reducing one row at width `n`. -/
def insertionBudget (n : ℕ) : ℕ := 4 * n ^ 2 + 4 * n

/-- The bit-operation bound for constructing the entire kernel basis at one check. -/
def backSubstitutionBudget (n : ℕ) : ℕ := n + n * (n * (2 + 5 * n))

/-- Elimination is billed once per inserted row. Back substitution is billed at every check. -/
def incrementalBitOps {n : ℕ} (rows : List (Reg n)) (k : ℕ) : ℕ :=
  (booleanEchelonRun (rows.take k)).bitOps + ∑ j ∈ Finset.range (k + 1),
    (booleanKernelBasisFull (booleanEchelonRun (rows.take j)).pivots).2

/-- The bit-operation ledger grows linearly with the number of visited prefixes. -/
theorem incremental_bit_ops_le {n : ℕ} (rows : List (Reg n)) (k : ℕ) :
    incrementalBitOps rows k ≤ k * insertionBudget n + (k + 1) * backSubstitutionBudget n := by
  unfold incrementalBitOps
  apply Nat.add_le_add
  · exact (proposition1_actual_algorithm (rows.take k)).2.2.2.trans
      (Nat.mul_le_mul_right _ (List.length_take_le k rows))
  · calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), backSubstitutionBudget n := by
        apply Finset.sum_le_sum
        intro j _
        exact (proposition2_actual_algorithm (rows.take j)).2.2.2
      _ = _ := by simp

/-- One comparison per candidate generator covers all comparisons, including short-circuiting
checks. The reference label itself does not require a comparison. -/
def verificationComparisonCount {n : ℕ} (rows : List (Reg n)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), ((verificationInputs (rows.take j)).length - 1)

/-- The total verification query and comparison limits at `k` observed samples. -/
theorem verification_cost_le {n : ℕ} (rows : List (Reg n)) (k : ℕ) :
    verificationQueries rows k ≤ (k + 1) * (n + 1) ∧
      verificationComparisonCount rows k ≤ (k + 1) * n := by
  constructor
  · unfold verificationQueries
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (n + 1) :=
        Finset.sum_le_sum fun j _ => (check_cost_le (rows.take j)).1
      _ = _ := by simp
  · unfold verificationComparisonCount
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), n := by
        apply Finset.sum_le_sum
        intro j _
        have := (check_cost_le (rows.take j)).1
        omega
      _ = _ := by simp

/-- Gate costs in the chosen execution model, kept separate by operation type. -/
structure GatePrices where
  /-- Cost per Hadamard in a sampling trial. -/
  hadamard : ℕ
  /-- Cost per oracle call made coherently by a sampling trial. -/
  sampleOracle : ℕ
  /-- Cost per oracle call used to check a candidate generator or zero. -/
  verificationOracle : ℕ
  /-- Gate cost per elementary operation in the GF(2) ledger. -/
  bitOperation : ℕ
  /-- Gate cost of comparing two oracle output labels. -/
  labelComparison : ℕ

/-- Priced gate ledger of the actual sample word and the incremental classical checks. -/
def gateBill {n : ℕ} (prices : GatePrices) (rows : List (Reg n)) (k : ℕ) : ℕ :=
  k * (2 * n) * prices.hadamard + k * prices.sampleOracle +
  verificationQueries rows k * prices.verificationOracle +
  incrementalBitOps rows k * prices.bitOperation +
  verificationComparisonCount rows k * prices.labelComparison

/-- The sampling terms of the computable ledger equal the costs of the actual trial word. -/
theorem gate_bill_eq_actual {n : ℕ} (R : Type) [Fintype R] [DecidableEq R]
    (prices : GatePrices) (rows : List (Reg n)) (k : ℕ) :
    gateBill prices rows k = k * GateCount (actualSimonTrial (R := R) n) * prices.hadamard +
      k * QueryCount (actualSimonTrial (R := R) n) * prices.sampleOracle +
      verificationQueries rows k * prices.verificationOracle +
      incrementalBitOps rows k * prices.bitOperation +
      verificationComparisonCount rows k * prices.labelComparison := by
  obtain ⟨-, hg, hq⟩ := actualSimonTrial_resources (R := R) n
  rw [hg, hq, mul_one, gateBill]

/-- A uniform gate budget for `k` samples and at most `k + 1` checks. -/
def gateBudget (prices : GatePrices) (n k : ℕ) : ℕ :=
  k * (2 * n) * prices.hadamard + k * prices.sampleOracle +
  ((k + 1) * (n + 1)) * prices.verificationOracle +
  (k * insertionBudget n + (k + 1) * backSubstitutionBudget n) * prices.bitOperation +
  ((k + 1) * n) * prices.labelComparison

/-- The priced bill is bounded by the explicit budget, using the trial's actual gate and query
counts and the elementary GF(2) operation counters. -/
theorem gate_bill_le {n : ℕ} (prices : GatePrices) (rows : List (Reg n)) (k : ℕ) :
    gateBill prices rows k ≤ gateBudget prices n k := by
  obtain ⟨hv, hc⟩ := verification_cost_le rows k
  unfold gateBill gateBudget
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right _ hv)) (Nat.mul_le_mul_right _ (incremental_bit_ops_le rows k)))
    (Nat.mul_le_mul_right _ hc)

/-- On a finite record, only the prefix through the first certificate is charged. If no check
succeeds, the entire observed record is charged. -/
def observedGateBill {n : ℕ} {R : Type} [DecidableEq R]
    (prices : GatePrices) (f : BooleanVec n → R) (rows : List (Reg n)) : ℕ :=
  gateBill prices rows ((incrementalStop f rows).getD rows.length)

open scoped Classical in
/-- A successful rank-free stop bounds the gate bill at exactly its stopping prefix and
certifies recovery of the hidden subgroup and its cardinality. -/
theorem certified_stop_gate_budget {n : ℕ} {R : Type} [DecidableEq R]
    (prices : GatePrices) (f : BooleanVec n → R) (H : AddSubgroup (BooleanVec n))
    (hf : HidesSubgroup f H) (rows : List (Reg n))
    (hs : ∀ v ∈ rows, regBooleanEquiv n v ∈ booleanOrthogonal H)
    {k : ℕ} (hk : certifiedStop f rows = some k) :
    observedGateBill prices f rows ≤ gateBudget prices n k ∧
      booleanRowsSpan (candidateBasis (rows.take k)) = H ∧
      Fintype.card H = 2 ^ (candidateBasis (rows.take k)).length := by
  refine ⟨?_, certified_rank_recovery f H hf (rows.take k)
    (fun v hv => hs v (List.mem_of_mem_take hv)) (certifiedStop_spec f rows k hk).2⟩
  simpa [observedGateBill, incremental_stop_eq, hk] using gate_bill_le prices rows k

end Qatlib.Papers.ExactSimon97.StoppingCost
