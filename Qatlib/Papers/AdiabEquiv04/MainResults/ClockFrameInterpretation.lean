/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockFramed

@[expose] public section

/-!
# Interpret the terminal frame as the physical local matrices

In [AharonovEtAl2007Adiabatic], Theorem 3.1, the initial and final
endpoints share their local penalty terms. The terminal frame retains
each address and its row-major entries, which are interpreted by the
declared exact valuation of the source's gate labels.
-/

set_option autoImplicit false

noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
namespace SourceCircuit

/-- The address section and coefficient section are recovered without losing any symbols. -/
theorem output_words {g : ℕ} (c : SourceCircuit g) :
    c.output.filterMap readAddress = ClockTermCode.encode c.addresses ∧
      c.output.filterMap readCoefficient = ClockLocalRecord.emit c.stencils := by
  have h := frame_roundtrip (RawCompiler.outputBits c.keys) (ClockLocalRecord.emit c.stencils)
  exact ⟨h.1.trans c.address_word, h.2⟩

/-- Retain the actual address and gate label for every recovered stencil. -/
theorem output_stencils {g : ℕ} (c : SourceCircuit g) :
    ClockTermCode.decodeStencils c.two_le c.labels
      (n := (normalize c.keys).1) c.addresses.length (c.output.filterMap readAddress) =
      some (c.addresses.map (ClockTermCode.tagAddress c.two_le c.labels), []) := by
  rw [c.output_words.1]
  simpa using ClockTermCode.decode_stencils_roundtrip c.two_le c.labels c.addresses []

/-- Every physical local matrix entry is the interpretation of a symbol
from the corresponding contiguous block of the terminal coefficient word. -/
theorem output_matrix_entries {g : ℕ} (c : SourceCircuit g)
    (table : Fin g → GateBits → GateBits → ℂ)
    (hTable : ∀ (l : Fin c.length) row col, (c.gates l).W row col = table (c.labels l) row col)
    (a : ClockTermCode (normalize c.keys).1 c.length) (ha : a ∈ c.addresses) :
    let gs : GateSeq (normalize c.keys).1 := normalizedSeq (by have := c.two_le; omega : 0 < c.length) c.gates
    let layout := a.coeffLayout c.two_le c.labels
    let comp := a.computationWires
    let clock := a.clockWires c.two_le
    (∃ front back, c.output.filterMap readCoefficient = front ++ layout.record.entries ++ back) ∧
      ∀ x y : LocalClockBasis comp clock,
        let row := layout.view (extendClockWires comp clock x)
        let col := layout.view (extendClockWires comp clock y)
        localClockKernel comp clock (a.sourceMatrix c.two_le gs) x y =
          (layout.record.entries[(layout.record.cellIndex (row,col)).val]'(by
            rw [layout.record.entries_length, pow_two]
            exact (layout.record.cellIndex (row,col)).isLt)).denote table := by
  intro gs layout comp clock
  constructor
  · obtain ⟨front, back, hb⟩ := List.append_of_mem ha
    refine ⟨ClockLocalRecord.emit (front.map fun x => (x.coeffLayout c.two_le c.labels).record),
      ClockLocalRecord.emit (back.map fun x => (x.coeffLayout c.two_le c.labels).record), ?_⟩
    rw [c.output_words.2]
    simp [stencils, hb, ClockLocalRecord.emit, ClockTermCode.tagAddress, List.append_assoc, layout]
  · intro x y
    have hg (l : Fin c.length) (row col : GateBits) : (gs l).W row col = table (c.labels l) row col := by
      rw [show gs l = normalizedGate c.gates l from
        seq_at (by have := c.two_le; omega : 0 < c.length) c.gates l]
      exact hTable l row col
    let wires : Fin c.length → Fin (normalize c.keys).1 × Fin (normalize c.keys).1 :=
      sourceGateWires gs
    have hmem : a ∈ ClockTermCode.initial (normalize c.keys).1 c.length ++
        ClockTermCode.final wires := by
      change a ∈ ClockTermCode.clockInit :: ClockTermCode.final wires at ha
      rcases List.mem_cons.mp ha with he | ht
      · subst a
        exact List.mem_append_left _ (by simp [ClockTermCode.initial])
      · exact List.mem_append_right _ ht
    exact ClockTermCode.source_lookup table c.two_le gs c.labels hg a hmem x y

end SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
