/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.LowerBounds
public import Qatlib.Papers.OrderedSearch06.MainResults.General.Bit
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Attainment of the classical comparison count used as a baseline
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Bounds

open Finset
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped Real

variable {n k : ℕ} {ι : Type*}

/-- A query beyond the list is clamped to the rightmost valid position,
whose answer is known to be false. -/
def probe (n : ℕ) [NeZero n] (x : ℕ) : Fin n :=
  ⟨min x (n-1), by have := NeZero.pos n;omega⟩

/-- Clamping preserves the comparison on each promised input. -/
theorem probe_iff [NeZero n] (x : ℕ) (j : Fin n) : probe n x < j ↔ x < j.val := by
  change min x (n-1) < j.val ↔ x < j.val
  omega

/-- One midpoint comparison followed by the selected half-interval.
The transcript is produced from the comparison oracle alone. -/
def ask [NeZero n] (o : Fin n → Bool) : (k : ℕ) → ℕ → Transcript k
  | 0,_ => Fin.elim0
  | k+1,l =>
    let b := o (probe n (l + 2^k - 1))
    Fin.cons b (ask o k (if b then l+2^k else l))

/-- Read the binary decisions from the most significant end. -/
def decode : (k : ℕ) → ℕ → Transcript k → ℕ
  | 0,l,_ => l
  | k+1,l,t => decode k (if t 0 then l+2^k else l) (Fin.tail t)

/-- The decoder reconstructs the threshold whenever it lies in the
starting interval, even if the interval contains padding. -/
theorem locate [NeZero n] (j : Fin n) (k l : ℕ) (hl : l ≤ j.val) (hu : j.val < l+2^k) :
    decode k l (ask (fun i => decide (i < j)) k l) = j.val := by
  induction k generalizing l with
  | zero =>
    change l = j.val
    rw [pow_zero] at hu
    omega
  | succ k ih =>
    simp only [ask,decode,Fin.cons_zero,Fin.tail_cons,decide_eq_true_eq,probe_iff]
    rw [pow_succ] at hu
    have hp : 0 < 2^k := by positivity
    split <;> apply ih <;> omega

/-- The transcript lower bound is attained by real comparison queries
at the ceiling of the binary logarithm. -/
theorem binary [NeZero n] (hk : Nat.clog 2 n ≤ k) : ExactComparisonAlgorithm n k := by
  have hn := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hk
  refine ⟨fun j => ask (fun i => decide (i < j)) k 0,fun t => probe n (decode k 0 t),?_⟩
  intro j
  apply Fin.ext
  dsimp only
  rw [locate j k 0 (by omega) (by omega)]
  exact min_eq_left (by omega)

/-- Exact deterministic worst-case query complexity in the transcript
model, with an explicit binary-search witness for the upper bound. -/
theorem classical_optimal (n : ℕ) [NeZero n] :
    IsLeast {k : ℕ | ExactComparisonAlgorithm n k} (Nat.clog 2 n) :=
  ⟨binary le_rfl,fun _ h => (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (exactComparisonAlgorithm_card_le h)⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Bounds
