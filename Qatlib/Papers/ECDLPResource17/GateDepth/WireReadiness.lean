/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs

@[expose] public section

/-!
# Toffoli depth with zero-duration wire dependencies

[RoettelerEtAl2017], Section 5 ([arXiv v3](https://arxiv.org/pdf/1706.06752v3#page=20)),
counts Toffoli layers while
assigning no duration to other gates. Each gate still synchronizes its incident wires.
The earliest-start schedule is feasible and minimizes completion time on every wire
among schedules that respect the given order on each wire.

The input is a word of wire supports and durations. Synthesizing the arithmetic gates
and obtaining the empirical counts reported by the paper are separate problems.
-/

namespace Qatlib.Papers.ECDLPResource17.GateDepth

/-- A gate support with a flag indicating whether it costs a Toffoli layer. -/
structure Gate (Wire : Type) where
  wires : Finset Wire
  isToffoli : Bool

/-- Readiness times after executing a gate at the specified start time. -/
def Gate.place {Wire : Type} [DecidableEq Wire] (gate : Gate Wire)
    (ready : Wire → ℕ) (start : ℕ) (wire : Wire) : ℕ :=
  if wire ∈ gate.wires then start + (if gate.isToffoli then 1 else 0) else ready wire

/-- Start a gate when all its incident wires are ready. -/
def Gate.advance {Wire : Type} [DecidableEq Wire] (gate : Gate Wire)
    (ready : Wire → ℕ) : Wire → ℕ :=
  gate.place ready (gate.wires.sup ready)

/-- Schedule a gate word as early as permitted by its wire dependencies. -/
def earliest {Wire : Type} [DecidableEq Wire] (ready : Wire → ℕ) :
    List (Gate Wire) → (Wire → ℕ)
  | [] => ready
  | gate :: rest => earliest (gate.advance ready) rest

/-- A feasible schedule chooses a start time at least as large as each incident readiness. -/
inductive Feasible {Wire : Type} [DecidableEq Wire] :
    List (Gate Wire) → (Wire → ℕ) → (Wire → ℕ) → Prop
  | nil (ready : Wire → ℕ) : Feasible [] ready ready
  | cons (gate : Gate Wire) (rest : List (Gate Wire)) (ready final : Wire → ℕ)
      (start : ℕ) (available : ∀ wire ∈ gate.wires, ready wire ≤ start)
      (tail : Feasible rest (gate.place ready start) final) :
      Feasible (gate :: rest) ready final

/-- The earliest-start readiness vector is achievable. -/
theorem earliest_feasible {Wire : Type} [DecidableEq Wire] (word : List (Gate Wire))
    (ready : Wire → ℕ) : Feasible word ready (earliest ready word) := by
  induction word generalizing ready with
  | nil => exact .nil ready
  | cons gate rest ih =>
    exact .cons gate rest ready _ (gate.wires.sup ready)
      (fun _ hw => Finset.le_sup hw) (ih (gate.advance ready))

/-- The greedy readiness vector is minimal, even against a schedule starting with later
initial wire times. In particular, a zero-duration gate transmits its latest input
readiness to every incident wire. -/
theorem earliest_le_of_feasible {Wire : Type} [DecidableEq Wire]
    {word : List (Gate Wire)} {initial final : Wire → ℕ}
    (schedule : Feasible word initial final) {ready : Wire → ℕ} (hle : ready ≤ initial) :
    earliest ready word ≤ final := by
  induction schedule generalizing ready with
  | nil => exact hle
  | cons gate rest initial final start available tail ih =>
    apply ih
    intro wire
    unfold Gate.advance Gate.place
    by_cases hw : wire ∈ gate.wires
    · have hs : gate.wires.sup ready ≤ start :=
        Finset.sup_le fun w hmem => (hle w).trans (available w hmem)
      simpa [hw] using Nat.add_le_add_right hs (if gate.isToffoli then 1 else 0)
    · simpa [hw] using hle wire

/-- The Toffoli depth of a word is the latest completion time with all wires initially free. -/
def toffoliDepth {Wire : Type} [DecidableEq Wire] [Fintype Wire] (word : List (Gate Wire)) : ℕ :=
  Finset.univ.sup (earliest (fun _ => 0) word)

/-- The Toffoli depth is attained by a feasible schedule and is a lower bound for the
completion time of every feasible schedule. -/
theorem toffoli_depth_optimal {Wire : Type} [DecidableEq Wire] [Fintype Wire]
    (word : List (Gate Wire)) :
    Feasible word (fun _ => 0) (earliest (fun _ => 0) word) ∧
      ∀ {final : Wire → ℕ}, Feasible word (fun _ => 0) final →
        toffoliDepth word ≤ Finset.univ.sup final := by
  refine ⟨earliest_feasible word _, ?_⟩
  intro final schedule
  apply Finset.sup_le
  intro wire hw
  have h := earliest_le_of_feasible schedule (le_refl (fun _ : Wire => (0 : ℕ)))
  exact (h wire).trans (Finset.le_sup (f := final) hw)

end Qatlib.Papers.ECDLPResource17.GateDepth
