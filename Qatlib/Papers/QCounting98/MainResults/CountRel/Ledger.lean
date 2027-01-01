/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Program

@[expose] public section

/-!
# Actual per-history query accounting, including all repeated pilots and the last word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

open Qatlib.Foundations.QueryWordCore.Circuit

/-- Total expense of all calls up to and including the observed exit at stage `i`. -/
def ledger (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (cost : ∀ M, Circuit ((Fin N × Bool) × Fin M) → ℕ) (i : ℕ) : ℕ :=
  (∑ k ∈ range (i+1), ∑ _ : Fin (2*pairs N+1),
    cost (grid k) (program (walsh (k+2)) U)) +
  cost (c * grid i) (program (V i) U)

/-- Closed query bill at a fixed exit, prior to weighting by the probability of that exit. -/
def bill (N c i : ℕ) : ℕ :=
  (2 * pairs N + 1) * (∑ k ∈ range (i+1), grid k) + c * grid i

/-- The ledger comes directly from `QueryCount` on the underlying Count words. -/
theorem paid (V : ∀ i, Preparation (c * grid i)) (U : Preparation N) (i : ℕ) :
    ledger V U (fun _ => QueryCount) i = bill N c i := by
  dsimp only [ledger, bill]
  rw [(program_spec (V i) U (fun _ => false)).1, mul_sum]
  apply congrArg (fun a : ℕ => a + c * grid i)
  apply sum_congr rfl
  intro k _
  exact query_budget (walsh (k+2)) U _

/-- The corresponding count of fixed matrix gates also accounts for the two outer
matrices on every fresh call. -/
theorem paid_gates (V : ∀ i, Preparation (c * grid i)) (U : Preparation N) (i : ℕ) :
    ledger V U (fun _ => GateCount) i =
      7 * bill N c i + 2 * ((i+1) * (2*pairs N+1) + 1) := by
  have he (k : ℕ) : GateCount (program (P := grid k) (walsh (k+2)) U) = 7 * grid k + 2 :=
    (program_spec (walsh (k+2)) U (fun _ => false)).2.1
  dsimp only [ledger, bill]
  rw [(program_spec (V i) U (fun _ => false)).2.1]
  simp only [he, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_add, sum_add_distrib,
    card_range, ← mul_sum]
  ring

/-- Summing the actual dyadic clocks costs twice the final clock minus four. -/
theorem grid_sum (i : ℕ) : (∑ k ∈ range (i+1), grid k) + 4 = 2 * grid i := by
  induction i with
  | zero => simp [grid_initial]
  | succ i ih => rw [sum_range_succ, grid_next]; omega

/-- The exact bill is between fixed, input-independent multiples of the exit precision. -/
theorem bill_bounds (N c i : ℕ) :
    (2 * pairs N + 1 + c) * grid i ≤ bill N c i ∧
      bill N c i ≤ (2 * (2 * pairs N + 1) + c) * grid i := by
  have ha : grid i ≤ ∑ k ∈ range (i+1), grid k := by
    rw [sum_range_succ]
    omega
  have hb : ∑ k ∈ range (i+1), grid k ≤ 2 * grid i := by
    have := grid_sum i
    omega
  unfold bill
  rw [add_mul, add_mul (2 * (2 * pairs N + 1)) c]
  refine ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ ha) _, Nat.add_le_add_right ?_ _⟩
  rw [mul_assoc, mul_left_comm]
  simpa only [mul_left_comm] using Nat.mul_le_mul_left (2 * pairs N + 1) hb

end Qatlib.Papers.QCounting98.MainResults.CountRel
