/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseSampleIntegers
public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Linear Boolean gate cost for Hadamard sample counts

[Kitaev1995], Section 3.2. A balanced tree of ripple adders counts true
outcomes. Padding the unused leaves with zero permits a fixed circuit
shape and keeps the Boolean work linear in the sample size.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Counts true input bits with a complete binary tree of `2^k` leaves.
Missing inputs are zero wires, and the two subtree values are added at
each internal node. -/
def phaseBitCount : ℕ → List Bool → List Bool × ℕ
  | 0, xs => ([xs.headD false], 0)
  | k+1, xs =>
    let a := phaseBitCount k (xs.take (2^k))
    let b := phaseBitCount k (xs.drop (2^k))
    let r := binomialBitAdd (k+1) a.1 b.1 false
    (r.1, a.2+b.2+r.2)

/-- The balanced tree returns the exact population count. Its gate
counter is `10*2^k - 5*(k+2)` whenever the supplied bits fit the tree. -/
theorem phase_bit_count_spec (k : ℕ) (xs : List Bool) (hx : xs.length ≤ 2^k) :
    let r := phaseBitCount k xs
    binomialBitValue r.1 = xs.countP id ∧ r.1.length = k+1 ∧
      r.2 + 5*(k+2) = 10*2^k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => decide
    | cons b xs =>
      have he : xs = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons, pow_zero] at hx
        omega)
      subst xs
      cases b <;> decide
  | succ k ih =>
    let a := phaseBitCount k (xs.take (2^k))
    let b := phaseBitCount k (xs.drop (2^k))
    let r := binomialBitAdd (k+1) a.1 b.1 false
    have htake : (xs.take (2^k)).length ≤ 2^k := by simp
    have hdrop : (xs.drop (2^k)).length ≤ 2^k := by
      rw [List.length_drop]
      rw [pow_succ, Nat.mul_two] at hx
      omega
    obtain ⟨ha, haw, hag⟩ := ih _ htake
    obtain ⟨hb, hbw, hbg⟩ := ih _ hdrop
    change binomialBitValue a.1 = _ at ha
    change binomialBitValue b.1 = _ at hb
    obtain ⟨hv, hvw, hvg⟩ := binomial_bit_add (k+1) a.1 b.1 false haw.le hbw.le
    change binomialBitValue r.1 = xs.countP id ∧ r.1.length = k+1+1 ∧
      a.2+b.2+r.2+5*(k+1+2) = 10*2^(k+1)
    refine ⟨?_, hvw, ?_⟩
    · change binomialBitValue r.1 = _ at hv
      rw [hv, ha, hb, Bool.toNat_false, Nat.add_zero, ← List.countP_append, List.take_append_drop]
    · change a.2+5*(k+2) = _ at hag
      change b.2+5*(k+2) = _ at hbg
      change r.2 = _ at hvg
      rw [hvg, pow_succ, Nat.mul_two]
      omega

/-- Population count agrees with the sum of the bits as natural numbers. -/
private theorem phase_count_eq_sum_bits (xs : List Bool) :
    xs.countP id = (xs.map Bool.toNat).sum := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ih, Nat.add_comm]

/-- Counts the cosine and sine outcome blocks by two fixed balanced trees. -/
def phaseSampleCountBits (s : ℕ) (x : Fin (s+s) → Bool) : (List Bool × List Bool) × ℕ :=
  let a := phaseBitCount s.size (List.ofFn fun j : Fin s => x (Fin.castAdd s j))
  let b := phaseBitCount s.size (List.ofFn fun j : Fin s => x (Fin.natAdd s j))
  ((a.1,b.1),a.2+b.2)

/-- Both output registers contain the exact source sample counts, using
at most `40*s` Boolean gates in total. -/
theorem phase_sample_count_bits_spec (s : ℕ) (x : Fin (s+s) → Bool) :
    let r := phaseSampleCountBits s x
    (binomialBitValue r.1.1, binomialBitValue r.1.2) = phaseSampleCounts s x ∧
      r.1.1.length = s.size+1 ∧ r.1.2.length = s.size+1 ∧ r.2 ≤ 40*s := by
  cases s with
  | zero =>
    simp [phaseSampleCountBits, phaseSampleCounts, phaseBitCount, binomialBitValue]
  | succ n =>
    let s := n+1
    let A := List.ofFn fun j : Fin s => x (Fin.castAdd s j)
    let B := List.ofFn fun j : Fin s => x (Fin.natAdd s j)
    let a := phaseBitCount s.size A
    let b := phaseBitCount s.size B
    have hfit : s ≤ 2^s.size := (Nat.lt_size_self s).le
    have hA : A.length ≤ 2^s.size := by simpa only [A, List.length_ofFn] using hfit
    have hB : B.length ≤ 2^s.size := by simpa only [B, List.length_ofFn] using hfit
    obtain ⟨ha, haw, hag⟩ := phase_bit_count_spec s.size A hA
    obtain ⟨hb, hbw, hbg⟩ := phase_bit_count_spec s.size B hB
    have hs : 0 < s := Nat.succ_pos n
    have hsize := Nat.size_pos.mpr hs
    have hhalf : 2^(s.size-1) ≤ s := Nat.lt_size.mp (by omega)
    have hdouble : 2^s.size ≤ 2*s := by
      calc
        _ = 2^(s.size-1)*2 := by
          conv_lhs => rw [show s.size = (s.size-1)+1 by omega]
          rw [pow_succ]
        _ ≤ 2*s := by omega
    change (binomialBitValue a.1, binomialBitValue b.1) = phaseSampleCounts s x ∧
      a.1.length = s.size+1 ∧ b.1.length = s.size+1 ∧ a.2+b.2 ≤ 40*s
    refine ⟨?_, haw, hbw, ?_⟩
    · change binomialBitValue a.1 = _ at ha
      change binomialBitValue b.1 = _ at hb
      rw [ha, hb, phase_count_eq_sum_bits, phase_count_eq_sum_bits]
      simp only [phaseSampleCounts, A, B, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    · change a.2+5*(s.size+2) = _ at hag
      change b.2+5*(s.size+2) = _ at hbg
      omega

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
