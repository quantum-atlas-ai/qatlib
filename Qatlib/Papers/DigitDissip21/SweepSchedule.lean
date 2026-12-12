/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.DigitDissip21.Tolerance

/-!
# Channel execution and ancilla reuse in repeated sweeps

[DigitDissip21], Eq. (7) and Sections III–IV. A sweep executes the given
chronological list of reset-and-discard cycles; its repeated execution uses
the same register of bath spins. The one-bath-spin-per-system-spin setup
is the specialization used in the source's simulation examples.
-/

@[expose] public section

namespace Qatlib.Papers.DigitDissip21.SweepSchedule

open Qatlib.Papers.DigitDissip21
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

variable {D : ℕ}

/-- Appending two lists of cycles executes their two sweeps in chronological order. -/
theorem sweep_append_apply (front back : List (QuantumChannel D D)) (ρ : Operator D) :
    (sweep D (front ++ back)).map ρ = (sweep D back).map ((sweep D front).map ρ) := by
  induction front generalizing ρ with
  | nil => rfl
  | cons cycle rest ih => exact ih (cycle.map ρ)

/-- A sweep can be applied before or after any number of its own iterates. -/
private theorem run_commute (C : QuantumChannel D D) (ρ : Operator D) (n : ℕ) :
    run C (C.map ρ) n = C.map (run C ρ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change C.map (run C (C.map ρ) n) = C.map (C.map (run C ρ n))
    rw [ih]

/-- The flattened sequence of channel calls actually implements the iterated digital sweep. -/
theorem execute_repeated_sweep (cycles : List (QuantumChannel D D)) (ρ : Operator D) (n : ℕ) :
    (sweep D ((List.replicate n cycles).flatten)).map ρ = run (sweep D cycles) ρ n := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, sweep_append_apply, ih, run_commute]
    rfl

/-- The implementing sequence makes n times as many calls as one pass through the cycle list. -/
theorem execute_with_cycle_count (cycles : List (QuantumChannel D D)) (ρ : Operator D) (n : ℕ) :
    let schedule := (List.replicate n cycles).flatten
    (sweep D schedule).map ρ = run (sweep D cycles) ρ n ∧
      schedule.length = n * cycles.length := by
  refine ⟨execute_repeated_sweep cycles ρ n, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, Nat.succ_mul, Nat.add_comm, ih]

/-- The joint bit register of the one-to-one local bath setup is the disjoint union of
the system wires and one bath wire for each system wire. A sweep reuses these wires. -/
abbrev LocalBathWire (systemSpins : ℕ) := Fin systemSpins ⊕ Fin systemSpins

/-- One bath spin per system spin adds exactly the number of system wires to the live register. -/
theorem local_bath_register (systemSpins : ℕ) :
    Fintype.card (LocalBathWire systemSpins) = systemSpins + systemSpins := by
  simp

end Qatlib.Papers.DigitDissip21.SweepSchedule
