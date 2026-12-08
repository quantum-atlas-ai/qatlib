/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockRepeatCopy

@[expose] public section

/-!
# Native computation of the identity-padding multiplicity

A positive reciprocal budget is stored as a unary predecessor. The
repeat machine doubles that predecessor and adds one. Its next run
multiplies by the number of original gates, read directly from the tag
tape, to give the identity count in Lemma 3.10 of [AharonovEtAl2007Adiabatic].
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockPadCount

/-- Repeated blocks of one symbol concatenate to a unary multiplication. -/
private theorem unary_mul {A : Type} (x : A) (m n : ℕ) :
    (List.replicate m (List.replicate n x)).flatten = List.replicate (m * n) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm, List.replicate_add]

/-- Identity pads for an original gate count n and reciprocal precision q. -/
def pads (n q : ℕ) : ℕ := 2 * n * q - n

/-- The identity count factors as a per-gate multiplicity times the original gate count. -/
theorem pads_eq (n q : ℕ) : pads n q = n * (2 * q - 1) := by
  rw [pads, Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm n 2]

/-- Cost of constructing the per-gate multiplicity from a positive budget. -/
def tickCost (q : ℕ) : ℕ := 7 * (q - 1) + 1

/-- Cost of constructing all pad tokens given the per-gate multiplicity. -/
def padCost (n q : ℕ) : ℕ := 2 * pads n q + 3 * n + 1

/-- The first repeat run computes the exact per-gate multiplicity in unary. -/
theorem ticks {A : Type} (marker : A) (q : ℕ) (hq : 1 ≤ q) :
    ClockRepeat.At marker (tickCost q)
      (ClockRepeat.cfg (some none) (List.replicate (q - 1) marker) [marker, marker] [] [marker])
      (ClockRepeat.cfg none [] [marker, marker] [] (List.replicate (2 * q - 1) marker)) := by
  have hd : (List.replicate (q - 1) [marker, marker]).flatten ++ [marker] =
      List.replicate (2 * q - 1) marker := by
    change (List.replicate (q - 1) (List.replicate 2 marker)).flatten ++ List.replicate 1 marker = _
    rw [unary_mul, ← List.replicate_add, show (q - 1) * 2 + 1 = 2 * q - 1 by omega]
  simpa only [tickCost, List.length_replicate, show ([marker, marker] : List A).length = 2 from rfl,
    show (2 : ℕ) * 2 + 3 = 7 from rfl, Nat.mul_comm (q - 1) 7, hd] using
    ClockRepeat.runs marker (List.replicate (q - 1) marker) [marker, marker] [marker]

/-- The second repeat run counts the original tags and produces exactly the required pads. -/
theorem counts {A : Type} (marker : A) (tags : List A) (q : ℕ) :
    ClockRepeat.At marker (padCost tags.length q)
      (ClockRepeat.cfg (some none) tags (List.replicate (2 * q - 1) marker) [] [])
      (ClockRepeat.cfg none [] (List.replicate (2 * q - 1) marker) []
        (List.replicate (pads tags.length q) marker)) := by
  have hstep : tags.length * (2 * (2 * q - 1) + 3) + 1 = padCost tags.length q := by
    simp only [padCost, pads_eq, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm tags.length 2,
      Nat.mul_comm tags.length 3]
  have h := ClockRepeat.runs marker tags (List.replicate (2 * q - 1) marker) []
  rw [List.length_replicate, hstep, List.append_nil, unary_mul, ← pads_eq] at h
  exact h

/-- Preserve the original tags while providing the counter that the second run consumes. -/
theorem copy_tags {A : Type} (marker : A) (tags : List A) :
    ClockCopy.At marker (2 * tags.length + 2) (ClockCopy.cfg (some false) tags [] [])
      (ClockCopy.cfg none tags [] tags) := by
  simpa only [List.append_nil] using ClockCopy.runs marker tags []

/-- One copy gives two identical pad counters for the label and address repetitions. -/
theorem copy_pads {A : Type} (marker : A) (n q : ℕ) :
    let counter := List.replicate (pads n q) marker
    ClockCopy.At marker (2 * pads n q + 2) (ClockCopy.cfg (some false) counter [] [])
      (ClockCopy.cfg none counter [] counter) := by
  simpa only [List.length_replicate, List.append_nil] using
    ClockCopy.runs marker (List.replicate (pads n q) marker) []

/-- Run the actual repeat machine on a pad counter and any encoded seed. -/
theorem suffix {A : Type} (marker : A) (n q : ℕ) (seed : List A) :
    let counter := List.replicate (pads n q) marker
    ClockRepeat.At marker (pads n q * (2 * seed.length + 3) + 1)
      (ClockRepeat.cfg (some none) counter seed [] [])
      (ClockRepeat.cfg none [] seed [] (List.replicate (pads n q) seed).flatten) := by
  simpa only [List.length_replicate, List.append_nil] using
    ClockRepeat.runs marker (List.replicate (pads n q) marker) seed []

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockPadCount
