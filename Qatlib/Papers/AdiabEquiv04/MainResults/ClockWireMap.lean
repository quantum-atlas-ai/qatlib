/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockWireNormalize

@[expose] public section

/-!
# Recoverable renumbering of the gates of the source circuit

The normalized wire list preserves gate order, distinct wire endpoints,
and the original local gate matrix. The original numeric addresses are
recovered from the first-occurrence slots using the source field table.
-/

set_option autoImplicit false

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- The first (L) gates give a binary wire field table in circuit order. -/
def gateKeys {n : ℕ} (L : ℕ) (gates : GateSeq n) : List WirePair :=
  List.ofFn fun l : Fin L => ((gates l).i.val.bits, (gates l).j.val.bits)

/-- The actual source gates always have their two fields in the table. -/
theorem gate_fields {n L : ℕ} (gates : GateSeq n) (l : Fin L) :
    (gates l).i.val.bits ∈ fields (gateKeys L gates) ∧
      (gates l).j.val.bits ∈ fields (gateKeys L gates) := by
  have member : ((gates l).i.val.bits, (gates l).j.val.bits) ∈ gateKeys L gates :=
    List.mem_ofFn.mpr ⟨l, rfl⟩
  exact ⟨List.mem_flatMap.mpr ⟨_, member, by simp⟩,
    List.mem_flatMap.mpr ⟨_, member, by simp⟩⟩

/-- The normalized register size is bounded independently of the
largest original (binary) wire address. -/
theorem gate_width {n : ℕ} (L : ℕ) (gates : GateSeq n) :
    (normalize (gateKeys L gates)).1 = 2 * L := by
  rw [normalize_width, gateKeys, List.length_ofFn]

/-- The finite normalized slot of an address known to occur. -/
def slot (table : List WirePair) (address : ℕ) (h : address.bits ∈ fields table) :
    Fin (normalize table).1 :=
  ⟨(scan address.bits (fields table)).1, (rank_recover table h).1⟩

/-- A normalized slot decodes to the exact original numeric address. -/
theorem slot_recovers (table : List WirePair) (address : ℕ) (h : address.bits ∈ fields table) :
    (recover table (slot table address h).val).map decode = some address :=
  recover_bits table address h

/-- The same gate matrix acts on the two normalized wire slots in the
same order. Both slots remain distinct. -/
def normalizedGate {n L : ℕ} (gates : GateSeq n) (l : Fin L) :
    TwoQubitGate (normalize (gateKeys L gates)).1 where
  i := slot (gateKeys L gates) (gates l).i.val (gate_fields gates l).1
  j := slot (gateKeys L gates) (gates l).j.val (gate_fields gates l).2
  hij := by
    intro same
    have hl := slot_recovers (gateKeys L gates) (gates l).i.val (gate_fields gates l).1
    have hr := slot_recovers (gateKeys L gates) (gates l).j.val (gate_fields gates l).2
    rw [same, hr] at hl
    exact (gates l).hij (Fin.ext (Option.some.inj hl.symm))
  W := (gates l).W
  unitary := (gates l).unitary

/-- The gate wire pairs in the normalized input are exactly the
addresses of the relabeled gates, in the original gate order. -/
theorem gate_pairs {n : ℕ} (L : ℕ) (gates : GateSeq n) :
    (normalize (gateKeys L gates)).2 =
      List.ofFn (fun l : Fin L => ((normalizedGate gates l).i.val, (normalizedGate gates l).j.val)) := by
  unfold normalize
  simp only [gateKeys, List.map_ofFn]
  rfl

/-- The recovered original wire addresses and the original gate
coefficient table agree with each relabeled gate exactly. -/
theorem gate_recovers {n L : ℕ} (gates : GateSeq n) (l : Fin L) :
    (recover (gateKeys L gates) (normalizedGate gates l).i.val).map decode = some (gates l).i.val ∧
      (recover (gateKeys L gates) (normalizedGate gates l).j.val).map decode = some (gates l).j.val ∧
      (normalizedGate gates l).W = (gates l).W :=
  ⟨slot_recovers _ _ (gate_fields gates l).1, slot_recovers _ _ (gate_fields gates l).2, rfl⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
