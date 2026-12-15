/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Testing.SubsetSumQuery.Exchange
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle costs of a cached-sum walk

The cache update uses an inverse addition and a forward addition.
Evaluation of the tested polynomial is charged to a separate oracle.
An upper bound on both update and check slots gives a bound on their
separate calls and the total, including the initial subset sums.
-/

@[expose] public section

namespace Qatlib.Concepts.SubsetSumQuery.WalkLedger

/-- A finite ring has an injective fixed-width encoding. This does not
assume commutative multiplication. The operations below act on valid labels. -/
structure RingEncoding (R : Type*) [Ring R] [Fintype R] (width : ℕ) where
  encode : R ↪ (Fin width → Bool)

/-- In-place addition is reversible on valid ring labels. -/
def additionQuery {R : Type*} [AddCommGroup R] : R × R ≃ R × R where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp [add_comm p.1 p.2]
  right_inv p := by simp [add_comm p.1 (p.2 - p.1)]

/-- The reversible target-register action used for multiplication and for
polynomial evaluations. -/
def xorTarget {X : Type*} {w : ℕ} (f : X → Fin w → Bool) (x : X)
    (target : Fin w → Bool) : Fin w → Bool :=
  fun i => Bool.xor (target i) (f x i)

/-- Calling the same XOR oracle twice restores the target. -/
theorem xorTarget_involutive {X : Type*} {w : ℕ} (f : X → Fin w → Bool) (x : X) :
    Function.Involutive (xorTarget f x) := by
  intro target
  funext i
  change Bool.xor (Bool.xor (target i) (f x i)) (f x i) = target i
  cases target i <;> cases f x i <;> rfl

/-- The cache can use its first supplied generator as an accumulator without
an oracle call and add each later generator. -/
def sumSetup {R : Type*} [AddCommGroup R] (entries : List R) : R × ℕ :=
  match entries with
  | [] => (0, 0)
  | head :: tail => (tail.foldl (· + ·) head, tail.length)

/-- The preparation payload is the sum and costs one addition after each
first entry. -/
theorem sumSetup_spec {R : Type*} [AddCommGroup R] (entries : List R) :
    sumSetup entries = (entries.sum, entries.length - 1) := by
  have hfold (xs : List R) (a : R) : xs.foldl (· + ·) a = a + xs.sum := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp [ih, add_assoc]
  cases entries <;> simp [sumSetup, hfold]

/-- Total calls to the ring operations and the evaluation oracle, respectively. -/
structure QueryBill where
  ringCalls : ℕ
  evaluationCalls : ℕ
  deriving DecidableEq

/-- With `s` update slots and `t` checks, charge initialization, two
additive calls per updated coordinate, and one evaluation per check. -/
def walkBill (m l s t : ℕ) : QueryBill :=
  ⟨m * (l - 1) + s * (2 * m), t⟩

/-- A common slot budget bounds the combined count by the source's
setup term plus three ring/evaluation calls per coordinate and slot. -/
theorem walkBill_total_le {m l s t rounds : ℕ} (hm : 0 < m)
    (hs : s ≤ rounds) (ht : t ≤ rounds) :
    (walkBill m l s t).ringCalls + (walkBill m l s t).evaluationCalls ≤
      m * (l - 1) + rounds * (3 * m) := by
  calc
    _ ≤ m * (l - 1) + rounds * (2 * m) + rounds := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _) ht
    _ ≤ _ := by
      have h := Nat.mul_le_mul_left rounds (show 1 ≤ m by omega)
      rw [Nat.mul_one] at h
      have he : rounds * (3 * m) = rounds * (2 * m) + rounds * m := by ring
      omega

/-- At the relaxed choice `k = t^(m+1)`, `l = t^m`, a one-coordinate
marked fraction at least `beta/t` gives the claimed `t^m` scale for the
supplied inverse-square-root walk cost. -/
theorem balanced_slots (t beta p : ℝ) (m : ℕ) (ht : 0 < t) (hb : 0 < beta)
    (hp : beta / t ≤ p) :
    Real.sqrt (2 * t ^ m / p ^ m) ≤ Real.sqrt (2 / beta ^ m) * t ^ m := by
  have hbase : 0 < beta / t := div_pos hb ht
  have hm : (beta / t) ^ m ≤ p ^ m := pow_le_pow_left₀ hbase.le hp _
  apply le_trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 2 * t ^ m) (pow_pos hbase _) hm))
  rw [div_pow, div_div_eq_mul_div]
  calc
    Real.sqrt (2 * t ^ m * t ^ m / beta ^ m) =
        Real.sqrt ((2 / beta ^ m) * (t ^ m) ^ 2) := by congr 1; ring
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 2 / beta ^ m),
      Real.sqrt_sq (pow_nonneg ht.le _)]
    _ ≤ _ := le_rfl

end Qatlib.Concepts.SubsetSumQuery.WalkLedger
