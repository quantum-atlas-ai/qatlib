/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFrameInterpretation

@[expose] public section

/-!
# Recover the finite gate references from the emitted coefficient blocks

The same symbols that carry the five-local entries also carry every
gate reference needed by the three-local transitions. Partitioning the
word only needs the term addresses, including first and last clock steps.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults

namespace ClockCoefficient

/-- The label carried by a table-entry token, regardless of its indices. -/
def gateLabel {Gate : Type} : ClockCoefficient Gate → Option Gate
  | .gate g _ _ _ => some g
  | _ => none

end ClockCoefficient

namespace ClockLocalRecord

/-- A propagation stencil has exactly one gate label. -/
def gateLabel {Gate : Type} : ClockLocalRecord Gate → Option Gate
  | .first g | .interior g | .last g => some g
  | _ => none

/-- A propagation cell carries only its record's own label, if any. -/
private theorem prop_label {Gate : Type} (g : Gate) (p q : Option Bool) (x y : GateBits) :
    (propCell g p q x y).gateLabel = none ∨ (propCell g p q x y).gateLabel = some g := by
  cases p with
  | none => exact Or.inl rfl
  | some a =>
    cases q with
    | none => cases a <;> exact Or.inl rfl
    | some b =>
      cases a <;> cases b <;> simp only [propCell]
      · split <;> exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · split <;> exact Or.inl rfl

/-- Only the stencil's gate label can occur in any of its entries. -/
private theorem cell_label {Gate : Type} (a : ClockLocalRecord Gate) (x y : a.Basis) :
    (a.cell x y).gateLabel = none ∨ (a.cell x y).gateLabel = a.gateLabel := by
  cases a with
  | clockInit | input | clockPenalty =>
    left
    simp only [cell]
    split <;> rfl
  | first g | interior g | last g => exact prop_label g _ _ _ _

/-- Every explicit local cell is present in its emitted record. -/
private theorem cell_mem_entries {Gate : Type} (a : ClockLocalRecord Gate) (x y : a.Basis) :
    a.cell x y ∈ a.entries := by
  rw [← a.entries_get x y]
  exact List.getElem_mem _

/-- Taking the first gate-table reference recovers the unique label. -/
theorem recover_gate_label {Gate : Type} (a : ClockLocalRecord Gate) :
    a.entries.findSome? ClockCoefficient.gateLabel = a.gateLabel := by
  have hCell : ∀ c ∈ a.entries, c.gateLabel = none ∨ c.gateLabel = a.gateLabel := by
    intro c hc
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
    rw [← hi]
    exact cell_label a _ _
  cases h : a.entries.findSome? ClockCoefficient.gateLabel with
  | some g =>
    obtain ⟨c, hc, hg⟩ := List.exists_of_findSome?_eq_some h
    rcases hCell c hc with hn | hl
    · rw [hn] at hg
      cases hg
    · exact hg.symm.trans hl
  | none =>
    have hEmpty := List.findSome?_eq_none_iff.mp h
    cases a with
    | clockInit | input | clockPenalty => rfl
    | first g =>
      have hbad := hEmpty _ (cell_mem_entries (.first g) ![0, 0, 1, 0] ![0, 0, 0, 0])
      change some g = none at hbad
      cases hbad
    | interior g =>
      have hbad := hEmpty _ (cell_mem_entries (.interior g) ![0, 0, 1, 1, 0] ![0, 0, 1, 0, 0])
      change some g = none at hbad
      cases hbad
    | last g =>
      have hbad := hEmpty _ (cell_mem_entries (.last g) ![0, 0, 1, 1] ![0, 0, 1, 0])
      change some g = none at hbad
      cases hbad

end ClockLocalRecord

namespace ClockTermCode

/-- The record's gate label is found at its propagation step. -/
def gateLabel {Gate : Type} {n L : ℕ} (tags : Fin L → Gate) : ClockTermCode n L → Option Gate
  | .propagation l _ _ => some (tags l)
  | _ => none

/-- The shape determines its coefficient-block length before the label is known. -/
def coefficientCount {n L : ℕ} (hL : 2 ≤ L) (a : ClockTermCode n L) : ℕ :=
  (a.coeffLayout hL (fun _ => ())).record.entries.length

/-- The output block length is independent of its finite gate reference. -/
private theorem coefficient_count_eq {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) (tags : Fin L → Gate)
    (a : ClockTermCode n L) : (a.coeffLayout hL tags).record.entries.length = a.coefficientCount hL := by
  cases a with
  | clockInit | input | clockPenalty => rfl
  | propagation l i j =>
    by_cases h0 : l.val = 0
    · simp [coefficientCount, coeffLayout, h0, ClockLocalRecord.entries_length]
    · by_cases h1 : l.val = L - 1
      · simp only [coefficientCount, coeffLayout, ite_eq_right h0, ite_eq_left h1, ClockLocalRecord.entries_length]
      · simp [coefficientCount, coeffLayout, h0, h1, ClockLocalRecord.entries_length]

/-- Scanning the blocks named by an address list recovers its gate-table references in order. -/
def readGateLabels {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) :
    List (ClockTermCode n L) → List (ClockCoefficient Gate) → List Gate
  | [], _ => []
  | a :: as, word =>
    let count := a.coefficientCount hL
    ((word.take count).findSome? ClockCoefficient.gateLabel).toList ++
      readGateLabels hL as (word.drop count)

/-- Each parsed coefficient block supplies exactly its source gate label. -/
theorem read_gate_labels_emit {Gate : Type} {n L : ℕ} (hL : 2 ≤ L)
    (tags : Fin L → Gate) (addresses : List (ClockTermCode n L)) :
    readGateLabels hL addresses (ClockLocalRecord.emit (addresses.map fun a => (a.coeffLayout hL tags).record)) =
      addresses.filterMap (gateLabel tags) := by
  induction addresses with
  | nil => rfl
  | cons a rest ih =>
    let r := (a.coeffLayout hL tags).record
    let tail := ClockLocalRecord.emit (rest.map fun t => (t.coeffLayout hL tags).record)
    change (((r.entries ++ tail).take (a.coefficientCount hL)).findSome? ClockCoefficient.gateLabel).toList ++
      readGateLabels hL rest ((r.entries ++ tail).drop (a.coefficientCount hL)) =
        (a :: rest).filterMap (gateLabel tags)
    rw [List.take_left' (coefficient_count_eq hL tags a), List.drop_left' (coefficient_count_eq hL tags a),
      ClockLocalRecord.recover_gate_label, ih]
    have hg : r.gateLabel = a.gateLabel tags := by
      cases a with
      | clockInit | input | clockPenalty => rfl
      | propagation l i j =>
        dsimp only [r, coeffLayout]
        split <;> first | rfl | split <;> rfl
    rw [hg]
    cases ha : a.gateLabel tags <;> simp [ha]

end ClockTermCode

namespace WireNormalize.ClockFrame

/-- Recover every gate reference from the endpoint word at the declared physical dimensions. -/
def readThreeGateLabels {g : ℕ} (n M : ℕ) (hM : 2 ≤ M) (word : List (Symbol g)) :
    Option (List (Fin g)) := do
  let (addresses, rest) ← ClockTermCode.read n M (M + n + (M - 1) + 1) (word.filterMap readAddress)
  if !rest.isEmpty then none
  else some (ClockTermCode.readGateLabels hM addresses (word.filterMap readCoefficient))

namespace SourceCircuit

/-- The terminal frame supplies the original gate references required by
the explicit unmasked three-local transitions, in circuit order. -/
theorem output_gate_labels {g : ℕ} (c : SourceCircuit g) :
    ClockTermCode.readGateLabels c.two_le c.addresses (c.output.filterMap readCoefficient) = c.tags := by
  rw [c.output_words.2]
  change ClockTermCode.readGateLabels c.two_le c.addresses
      (ClockLocalRecord.emit (c.addresses.map fun a => (a.coeffLayout c.two_le c.labels).record)) = _
  rw [ClockTermCode.read_gate_labels_emit]
  let label := ClockTermCode.gateLabel (n := (normalize c.keys).1) c.labels
  have hi : ((List.finRange (normalize c.keys).1).map ClockTermCode.input).filterMap label = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rfl
  have hp : ((List.finRange (c.length - 1)).map ClockTermCode.clockPenalty).filterMap label = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rfl
  change c.addresses.filterMap label = c.tags
  simp only [addresses, ClockTermCode.final, tags, List.filterMap_cons_none (show label .clockInit = none from rfl),
    List.filterMap_append, hi, hp, List.append_nil]
  rw [List.filterMap_map]
  change (List.finRange c.length).filterMap (some ∘ c.labels) = _
  rw [List.filterMap_eq_map]

/-- Both component streams of the terminal word suffice to recover all the gate tags. -/
theorem read_three_gate_labels {g : ℕ} (c : SourceCircuit g) :
    readThreeGateLabels (normalize c.keys).1 c.length c.two_le c.output = some c.tags := by
  have hcount : c.addresses.length = c.length + (normalize c.keys).1 + (c.length - 1) + 1 := by
    simp only [addresses, List.length_cons, ClockTermCode.final_length]
  have hread := ClockTermCode.read_encode_roundtrip c.addresses []
  unfold readThreeGateLabels
  rw [c.output_words.1, ← hcount, ← List.append_nil (ClockTermCode.encode c.addresses), hread]
  change some (ClockTermCode.readGateLabels c.two_le c.addresses (c.output.filterMap readCoefficient)) = _
  rw [c.output_gate_labels]

end SourceCircuit
end WireNormalize.ClockFrame
end Qatlib.Papers.AdiabEquiv04.MainResults
