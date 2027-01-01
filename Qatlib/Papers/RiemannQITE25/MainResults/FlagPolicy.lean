/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagAttainment

@[expose] public section

/-!
# The optimal measured cost of separate AND joins

Each flag is recovered completely before proceeding to the next.
The implementation charged at a later join may depend on earlier
records. This even allows the writer cost of that join to be chosen
retrospectively, a relaxation for the lower bound. The matching
implementation uses the same writer and readout at every join.
Collective recovery and gates shared by different joins lie outside
the accounting considered here.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagPolicy

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace (instrumentProb)
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout
open Qatlib.Papers.RiemannQITE25.MainResults.FlagHistory
open Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction

/-- One complete implementation per join, in erasure order. Future
choices can depend on the entire fine record so far. -/
inductive Policy {N : ℕ} : List (Merge N) → Type 1 where
  | stop : Policy []
  | step {m : Merge N} {ms : List (Merge N)} {J : Type} [Fintype J]
      (p : FlagLedger.Join J) (next : J → Policy ms) : Policy (m :: ms)

variable {N : ℕ} {m : Merge N} {ms : List (Merge N)}

/-- Conditional means, charging the writer once at each visited join. -/
def total : {ops : List (Merge N)} → Policy ops → ℝ
  | _, .stop => 0
  | _, @Policy.step _ _ _ J _ p next => FlagLedger.cost p + ∑ j : J,
      ‖amplitude (branch (p.records j)) p.phase‖ ^ 2 * total (next j)

/-- Unfold the conditional cost with actual trace probabilities and
the gate count of each executed word. -/
theorem charged {J : Type} [Fintype J] (p : FlagLedger.Join J) (next : J → Policy ms)
    (a : Fin 4 ≃ Pair) (b : Fin 8 ≃ Pair × Bool)
    {ρ : Matrix Pair Pair ℂ} (hρ : ρ.trace = 1) :
    total (.step (m := m) p next) =
      p.writer.length + ∑ j, instrumentProb (instrument p.complete a b)
        ((code p.phase * ρ * (code p.phase)ᴴ).submatrix b b) j *
        ((interactions (p.records j) : ℝ) + total (next j)) := by
  simp only [total,FlagLedger.cost,probability p.complete p.erases a b _ hρ,mul_add,
    Finset.sum_add_distrib,add_assoc]

/-- No uniformity or independence of successive records is needed. -/
theorem lower (t : Policy ms) : 7 * (ms.length : ℝ) / 2 ≤ total t := by
  induction t with
  | stop => simp [total]
  | @step m ms J inst p next ih =>
    have hc : 7 * (ms.length : ℝ) / 2 ≤ ∑ j,
        ‖amplitude (branch (p.records j)) p.phase‖ ^ 2 * total (next j) := by
      calc
        _ = ∑ j, ‖amplitude (branch (p.records j)) p.phase‖ ^ 2 *
            (7 * (ms.length : ℝ) / 2) := by
          rw [← Finset.sum_mul,unit_mass p.erases,one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (sq_nonneg _)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,total]
    linarith [FlagLedger.minimum p]

/-- Use the same measured join at every position and on every record. -/
def fixed : (ops : List (Merge N)) → Policy ops
  | [] => .stop
  | _ :: ops => .step FlagAttainment.witness (fun _ => fixed ops)

/-- The constant strategy attains the lower bound for every list. -/
theorem attained (ops : List (Merge N)) : total (fixed ops) = 7 * (ops.length : ℝ) / 2 := by
  induction ops with
  | nil => simp [fixed,total]
  | cons m ms ih =>
    simp only [fixed,total,FlagAttainment.attained,ih,← Finset.sum_mul,
      unit_mass FlagAttainment.witness.erases,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- The explicit measured circuit cost is the minimum for separately
erased flags even under conditional choices of general instruments.
The measured total in arXiv:2504.01065v1, p. 5, is lower by one half. -/
theorem sharp {n : ℕ} (hn : 2 ≤ n) (s : Schedule n) (r : ℝ)
    {ψ : QState (Reg n)} (hψ : Normalized ψ) :
    total (fixed s.ops.reverse) = TreeCost.expected s r ψ ∧
    TreeCost.expected s r ψ = (GateCount.dbqiteEntanglingCount n true : ℝ) + 1/2 ∧
    ∀ t : Policy s.ops.reverse, TreeCost.expected s r ψ ≤ total t := by
  have he : TreeCost.expected s r ψ = 7 * (s.ops.reverse.length : ℝ) / 2 := by
    rw [TreeCost.average s r hψ (by omega),List.length_reverse,merge_count,
      Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  exact ⟨(attained _).trans he.symm,(TreeCost.compare_printed s r hψ hn).1,
    fun t => he.le.trans (lower t)⟩

end Qatlib.Papers.RiemannQITE25.MainResults.FlagPolicy
