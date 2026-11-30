/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QCodeDecoding22.MainResults.MismatchBudget

/-!
# Consumer tests for Tanner mismatch budgets

The two vertex classes use distinct partitions of three qubits and report
local parity. The second check interleaves two halving rounds with a
sequential round that increases the decomposition weight.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QatlibTests.TannerMismatchRegression

open Qatlib.Papers.QCodeDecoding22

/-- Two different partitions into local views. -/
private def owner (a : Fin 2) (q : Fin 3) : Fin 2 :=
  if a = 0 then (if q = 0 then 0 else 1) else (if q = 1 then 1 else 0)

/-- Two of the three qubits are in error. -/
private def errorWord (q : Fin 3) : ZMod 2 := if q = 1 then 0 else 1

/-- The single local check is binary parity. -/
private def parity (x : Fin 3 → ZMod 2) : ZMod 2 := ∑ q, x q

example : hammingNorm (localWord (owner 0) errorWord 0) = 1 := by decide

example :
    ∃ ε : Fin 2 → Fin 2 → Fin 3 → ZMod 2,
      (∀ a v, parity (ε a v) = parity (localWord (owner a) errorWord v)) ∧
      hammingNorm (∑ a, ∑ v, (localWord (owner a) errorWord v + ε a v)) ≤ 8 := by
  obtain ⟨ε, _, hcheck, _, hweight⟩ :=
    exists_local_representatives_mismatch_le owner (fun _ _ => parity) errorWord
  have he : hammingNorm errorWord = 2 := by decide
  rw [he] at hweight
  exact ⟨ε, hcheck, hweight⟩

/-- A halving step, a positive increase, and another halving step. -/
private def potential : ℕ → ℕ
  | 0 => 8
  | 1 => 4
  | 2 => 7
  | 3 => 3
  | _ => 0

/-- Only the middle round is sequential. -/
private def parallel (k : ℕ) : Bool := decide (k ≠ 1)

example :
    (∑ k ∈ Finset.range 3, if parallel k then potential k else 0) + 2 * potential 3 ≤ 22 := by
  have hseq (k : ℕ) (hk : parallel k = false) : potential (k + 1) ≤ potential k + 3 := by
    have h : k = 1 := by simpa [parallel] using hk
    subst k
    decide
  have hpar (k : ℕ) (hk : parallel k = true) : 2 * potential (k + 1) ≤ potential k := by
    rcases k with _ | _ | _ | _ | k
    · decide
    · contradiction
    · decide
    · decide
    · exact Nat.le_refl 0
  have h := sum_parallel_weights_le potential (fun _ => 3) parallel hseq hpar 3
  exact h

end QatlibTests.TannerMismatchRegression
