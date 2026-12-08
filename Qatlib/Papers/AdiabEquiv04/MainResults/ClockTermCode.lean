/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction

@[expose] public section

/-!
# Wire addresses of the source Hamiltonian terms

The terms of [AharonovEtAl2007Adiabatic], §3.1.1, have explicit finite
addresses. Each propagation term refers to the corresponding input
gate matrix and touches its two computational wires and the clock
bit and its available neighbours. An address does not duplicate the
computational-basis matrix or assume an exact encoding for arbitrary
complex gate entries.
-/

set_option autoImplicit false

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The clock bit immediately to the left, clamped at the left endpoint. -/
def clockLeft {L : ℕ} (l : Fin L) : Fin L := ⟨l.val - 1, by omega⟩

/-- The clock bit immediately to the right, clamped at the right endpoint. -/
def clockRight {L : ℕ} (l : Fin L) : Fin L := ⟨min (l.val + 1) (L - 1), by omega⟩

/-- The clock support of a propagation term, with repeated endpoint
addresses automatically counted once. -/
def propagationClockWires {L : ℕ} (l : Fin L) : Finset (Fin L) :=
  {l, clockLeft l, clockRight l}

/-- Agreement of binary strings on a finite set of wire addresses. -/
def AgreeOnWires {m : ℕ} (S : Finset (Fin m)) (x y : Fin m → Fin 2) : Prop :=
  ∀ i ∈ S, x i = y i

/-- Both local clock patterns depend only on the addressed clock
bit and its available neighbours. -/
theorem propagation_patterns_on_wires {n L : ℕ} (hL : 2 ≤ L) (l : Fin L)
    (c d : ClockBasis L) (h : AgreeOnWires (propagationClockWires l) c d) :
    (prevPattern n L hL l c ↔ prevPattern n L hL l d) ∧
      (nextPattern n L hL l c ↔ nextPattern n L hL l d) := by
  have hMid := h l (by simp [propagationClockWires])
  have hLeft := h (clockLeft l) (by simp [propagationClockWires])
  have hRight := h (clockRight l) (by simp [propagationClockWires])
  by_cases hzero : l.val = 0
  · have hl : l = ⟨0, by omega⟩ := Fin.ext hzero
    have hr : clockRight l = ⟨1, by omega⟩ := by
      apply Fin.ext
      change min (l.val + 1) (L - 1) = 1
      omega
    rw [hl] at hMid
    rw [hr] at hRight
    simp only [prevPattern, nextPattern, dite_eq_left hzero, hMid, hRight, iff_self, and_self]
  · by_cases hlast : l.val = L - 1
    · have hl : l = ⟨L - 1, by omega⟩ := Fin.ext hlast
      have hr : clockLeft l = ⟨L - 2, by omega⟩ := by
        apply Fin.ext
        change l.val - 1 = L - 2
        omega
      rw [hl] at hMid
      rw [hr] at hLeft
      simp only [prevPattern, nextPattern, dite_eq_right hzero, dite_eq_left hlast, hMid, hLeft,
        iff_self, and_self]
    · have hr : clockRight l = ⟨l.val + 1, by omega⟩ := by
        apply Fin.ext
        change min (l.val + 1) (L - 1) = l.val + 1
        omega
      rw [hr] at hRight
      change c ⟨l.val - 1, by omega⟩ = d ⟨l.val - 1, by omega⟩ at hLeft
      simp only [prevPattern, nextPattern, dite_eq_right hzero, dite_eq_right hlast,
        hMid, hLeft, hRight, iff_self, and_self]

/-- One address identifies the term kind and its wire or input gate
indices. The gate matrix entries are read from the given input table. -/
inductive ClockTermCode (n L : ℕ) where
  | clockInit
  | input (wire : Fin n)
  | clockPenalty (edge : Fin (L - 1))
  | propagation (step : Fin L) (first second : Fin n)

namespace ClockTermCode

/-- The computational wire addresses used by a term code. -/
def computationWires {n L : ℕ} : ClockTermCode n L → Finset (Fin n)
  | .clockInit => ∅
  | .input wire => {wire}
  | .clockPenalty _ => ∅
  | .propagation _ first second => {first, second}

/-- The clock wire addresses used by a term code. -/
def clockWires {n L : ℕ} (hL : 2 ≤ L) : ClockTermCode n L → Finset (Fin L)
  | .clockInit => {⟨0, by omega⟩}
  | .input _ => {⟨0, by omega⟩}
  | .clockPenalty edge => {⟨edge.val, by omega⟩, ⟨edge.val + 1, by omega⟩}
  | .propagation step _ _ => propagationClockWires step

/-- The term addresses used at the initial endpoint. -/
def initial (n L : ℕ) : List (ClockTermCode n L) :=
  .clockInit :: (List.finRange n).map .input ++ (List.finRange (L - 1)).map .clockPenalty

/-- The term addresses used at the final endpoint. Each propagation
code refers to one input gate in order. -/
def final {n L : ℕ} (wires : Fin L → Fin n × Fin n) : List (ClockTermCode n L) :=
  (List.finRange L).map (fun l => .propagation l (wires l).1 (wires l).2) ++
    (List.finRange n).map .input ++ (List.finRange (L - 1)).map .clockPenalty

/-- A term code uses at most five wire addresses in total. -/
theorem wire_count_le_five {n L : ℕ} (hL : 2 ≤ L) (term : ClockTermCode n L) :
    (term.computationWires).card + (term.clockWires hL).card ≤ 5 := by
  cases term with
  | clockInit => simp [computationWires, clockWires]
  | input wire => simp [computationWires, clockWires]
  | clockPenalty edge =>
    simp only [computationWires, Finset.card_empty, Nat.zero_add, clockWires]
    exact Finset.card_le_two.trans (by decide : 2 ≤ 5)
  | propagation step first second =>
    exact Nat.add_le_add Finset.card_le_two Finset.card_le_three

/-- The initial address list has one initial-clock term, one term per
computational wire and one per adjacent clock pair. -/
theorem initial_length {n L : ℕ} (hL : 2 ≤ L) :
    (initial n L).length = n + L := by
  simp only [initial, List.length_append, List.length_cons, List.length_map, List.length_finRange]
  omega

/-- The final address list adds one propagation term per input gate. -/
theorem final_length {n L : ℕ} (wires : Fin L → Fin n × Fin n) :
    (final wires).length = L + n + (L - 1) := by
  simp only [final, List.length_append, List.length_map, List.length_finRange]

end ClockTermCode

end Qatlib.Papers.AdiabEquiv04.MainResults
