/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCoeffProp

@[expose] public section

/-!
# Exact coefficient descriptions of the physical clock terms

The entrywise symbols for the local matrices in [AharonovEtAl2007Adiabatic],
Theorem 3.1, can be evaluated using a declared gate table without rounding.
The local basis orders gate wires before clock wires.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

namespace ClockTermCode

/-- A local stencil equipped with its ordered source basis restriction. -/
structure EntryLayout (Gate : Type) (n L : ℕ) where
  /-- The stencil and its gate-table label. -/
  record : ClockLocalRecord Gate
  /-- Read the local bits in the order expected by the stencil. -/
  view : TotalBasis n L → record.Basis

/-- Read one coefficient of a local stencil at two full configurations. -/
def EntryLayout.coefficient {Gate : Type} {n L : ℕ} (layout : EntryLayout Gate n L)
    (x y : TotalBasis n L) : ClockCoefficient Gate :=
  layout.record.cell (layout.view x) (layout.view y)

/-- Select the stencil and ordered local wires for a term address. -/
def coeffLayout {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) (tags : Fin L → Gate) :
    ClockTermCode n L → EntryLayout Gate n L
  | .clockInit => ⟨.clockInit, fun x => ![x.2 ⟨0, by omega⟩]⟩
  | .input k => ⟨.input, fun x => ![x.1 k, x.2 ⟨0, by omega⟩]⟩
  | .clockPenalty e => ⟨.clockPenalty, fun x => ![x.2 ⟨e.val, by omega⟩, x.2 ⟨e.val + 1, by omega⟩]⟩
  | .propagation l i j =>
    if l.val = 0 then
      ⟨.first (tags l), fun x => ![x.1 i, x.1 j, x.2 l, x.2 (clockRight l)]⟩
    else if l.val = L - 1 then
      ⟨.last (tags l), fun x => ![x.1 i, x.1 j, x.2 (clockLeft l), x.2 l]⟩
    else
      ⟨.interior (tags l), fun x => ![x.1 i, x.1 j, x.2 (clockLeft l), x.2 l, x.2 (clockRight l)]⟩

/-- A propagation address must name the wires of its declared source gate. -/
def matchesGate {n L : ℕ} (gates : GateSeq n) : ClockTermCode n L → Prop
  | .propagation l i j => i = (gates l).i ∧ j = (gates l).j
  | _ => True

/-- Every generated term address is consistent with the source gate sequence. -/
theorem generated_match {n L : ℕ} (gates : GateSeq n) (a : ClockTermCode n L)
    (ha : a ∈ initial n L ++ final (sourceGateWires gates)) : a.matchesGate gates := by
  cases a with
  | clockInit | input | clockPenalty => trivial
  | propagation l i j =>
    let addresses := (List.finRange L).map
      (fun a => ClockTermCode.propagation a (gates a).i (gates a).j)
    have hm : ClockTermCode.propagation l i j ∈ addresses := by
      rcases List.mem_append.mp ha with h | h
      · simp [initial, List.mem_map] at h
      · unfold final at h
        rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact h
          · simp [List.mem_map] at h
        · simp [List.mem_map] at h
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hm
    cases hk
    exact ⟨rfl, rfl⟩

/-- Equality of the selected bits and the spectators characterizes equality of the full basis states. -/
private theorem selected_eq {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) (tags : Fin L → Gate)
    (a : ClockTermCode n L) (x y : TotalBasis n L)
    (hs : AgreeOffWirePair a.computationWires (a.clockWires hL) x y)
    (hcomp : ∀ j ∈ a.computationWires, ∃ k, ∀ z, (a.coeffLayout hL tags).view z k = z.1 j)
    (hclock : ∀ j ∈ a.clockWires hL, ∃ k, ∀ z, (a.coeffLayout hL tags).view z k = z.2 j) :
    (a.coeffLayout hL tags).view x = (a.coeffLayout hL tags).view y ↔ x = y := by
  refine ⟨?_, fun h => congrArg ((a.coeffLayout hL tags).view) h⟩
  intro h
  apply Prod.ext
  · funext j
    by_cases hj : j ∈ a.computationWires
    · obtain ⟨k, hk⟩ := hcomp j hj
      exact (hk x).symm.trans ((congrFun h k).trans (hk y))
    · exact hs.1 j hj
  · funext j
    by_cases hj : j ∈ a.clockWires hL
    · obtain ⟨k, hk⟩ := hclock j hj
      exact (hk x).symm.trans ((congrFun h k).trans (hk y))
    · exact hs.2 j hj

/-- A binary indicator gives the same exact scalar and symbolic entry. -/
private theorem indicator_cell {Gate : Type} (table : Gate → GateBits → GateBits → ℂ)
    (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℂ) else 0) =
      (if Q then ClockCoefficient.one else ClockCoefficient.zero).denote table := by
  by_cases hp : P
  · simp [hp, h.mp hp, ClockCoefficient.denote]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hq, ClockCoefficient.denote]

/-- The exact tagged coefficient interpreted at the selected wires equals the physical entry. -/
theorem source_cell {Gate : Type} (table : Gate → GateBits → GateBits → ℂ)
    {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (tags : Fin L → Gate)
    (hTable : ∀ (l : Fin L) row col, (gates l).W row col = table (tags l) row col)
    (a : ClockTermCode n L) (ha : a.matchesGate gates) (x y : TotalBasis n L)
    (hs : AgreeOffWirePair a.computationWires (a.clockWires hL) x y) :
    a.sourceMatrix hL gates x y =
      ((a.coeffLayout hL tags).coefficient x y).denote table := by
  classical
  cases a with
  | clockInit =>
    have h := selected_eq hL tags (.clockInit : ClockTermCode n L) x y hs
      (by simp [computationWires]) (by
        intro j hj
        simp only [clockWires, Finset.mem_singleton] at hj
        subst j
        exact ⟨⟨0, by change 0 < 1; decide⟩, fun _ => rfl⟩)
    simp only [sourceMatrix, Hclockinit, basisProj, coeffLayout, EntryLayout.coefficient, ClockLocalRecord.cell,
      Matrix.cons_val_zero] at h ⊢
    exact indicator_cell table _ _ (and_congr h.symm Iff.rfl)
  | input k =>
    have h := selected_eq hL tags (.input k) x y hs (by
        intro j hj
        simp only [computationWires, Finset.mem_singleton] at hj
        subst j
        exact ⟨⟨0, by change 0 < 2; decide⟩, fun _ => rfl⟩) (by
        intro j hj
        simp only [clockWires, Finset.mem_singleton] at hj
        subst j
        exact ⟨⟨1, by change 1 < 2; decide⟩, fun _ => rfl⟩)
    simp only [sourceMatrix, basisProj, coeffLayout, EntryLayout.coefficient, ClockLocalRecord.cell,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
    exact indicator_cell table _ _ (and_congr h.symm Iff.rfl)
  | clockPenalty e =>
    have h := selected_eq hL tags (.clockPenalty e) x y hs
      (by simp [computationWires]) (by
        intro j hj
        simp only [clockWires, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj <;> subst j
        · exact ⟨⟨0, by change 0 < 2; decide⟩, fun _ => rfl⟩
        · exact ⟨⟨1, by change 1 < 2; decide⟩, fun _ => rfl⟩)
    simp only [sourceMatrix, basisProj, coeffLayout, EntryLayout.coefficient, ClockLocalRecord.cell,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
    exact indicator_cell table _ _ (and_congr h.symm Iff.rfl)
  | propagation l i j =>
    obtain ⟨hi, hj⟩ := ha
    subst i j
    rw [sourceMatrix, source_prop_cell table (tags l) hL l (gates l) (hTable l) x y hs]
    by_cases h0 : l.val = 0
    · rw [coeffLayout, ite_eq_left h0]
      simp only [clockPhase, clock_neighbors_first hL l h0, gateCoordinates]
      rfl
    by_cases hl : l.val = L - 1
    · rw [coeffLayout, ite_eq_right h0, ite_eq_left hl]
      simp only [clockPhase, clock_neighbors_last l h0 hl, gateCoordinates]
      rfl
    · rw [coeffLayout, ite_eq_right h0, ite_eq_right hl]
      simp only [clockPhase, clock_neighbors_middle l h0 hl, gateCoordinates]
      rfl

/-- Every local entry of either endpoint is the interpretation of the symbol in its emitted list. -/
theorem source_lookup {Gate : Type} (table : Gate → GateBits → GateBits → ℂ)
    {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (tags : Fin L → Gate)
    (hTable : ∀ (l : Fin L) row col, (gates l).W row col = table (tags l) row col)
    (a : ClockTermCode n L) (ha : a ∈ initial n L ++ final (sourceGateWires gates))
    (x y : LocalClockBasis a.computationWires (a.clockWires hL)) :
    let row := (a.coeffLayout hL tags).view (extendClockWires a.computationWires (a.clockWires hL) x)
    let col := (a.coeffLayout hL tags).view (extendClockWires a.computationWires (a.clockWires hL) y)
    let record := (a.coeffLayout hL tags).record
    localClockKernel a.computationWires (a.clockWires hL) (a.sourceMatrix hL gates) x y =
      (record.entries[(record.cellIndex (row, col)).val]'(by
        rw [record.entries_length, pow_two]
        exact (record.cellIndex (row, col)).isLt)).denote table := by
  intro row col record
  rw [record.entries_get]
  apply source_cell table hL gates tags hTable a (a.generated_match gates ha)
  exact ⟨fun j hj => by simp [extendClockWires, hj], fun j hj => by simp [extendClockWires, hj]⟩

end ClockTermCode

end Qatlib.Papers.AdiabEquiv04.MainResults
