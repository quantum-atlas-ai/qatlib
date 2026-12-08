/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# Wire renumbering by the first occurrence of a binary address

The input retains binary labels even when their numeric values are
large. The normalized labels are positions in the ordered input fields.
The step counter measures the explicit bit comparisons and list scans
of this executable routine.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- One canonical binary wire key. -/
abbrev Key := List Bool

/-- The two wire keys of one gate, in its original order. -/
abbrev WirePair := Key × Key

/-- Compare two keys and count the observed pairs of symbols, including
the terminating observation when either key ends. -/
def compare : Key → Key → Bool × ℕ
  | [], [] => (true, 1)
  | a :: as, b :: bs =>
    if a = b then
      let next := compare as bs
      (next.1, next.2 + 1)
    else (false, 1)
  | [], _ :: _ | _ :: _, [] => (false, 1)

/-- The bit comparison reports exact equality of the input keys. -/
theorem compare_eq (x y : Key) : (compare x y).1 = true ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [compare]
  | cons a as ih =>
    cases y with
    | nil => simp [compare]
    | cons b bs =>
      by_cases h : a = b
      · subst b
        simp [compare, ih]
      · simp [compare, h]

/-- A comparison reads at most the first key and one end-marker. -/
theorem compare_le (x y : Key) : (compare x y).2 ≤ x.length + 1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [compare]
  | cons a as ih =>
    cases y with
    | nil => simp [compare]
    | cons b bs =>
      by_cases h : a = b
      · simpa [compare, h] using Nat.add_le_add_right (ih bs) 1
      · simp [compare, h]

/-- Find the first occurrence of a key while counting comparisons and
one scan operation per visited list cell. -/
def scan (key : Key) : List Key → ℕ × ℕ
  | [] => (0, 1)
  | head :: tail =>
    let matched := compare key head
    if matched.1 then (0, matched.2 + 1)
    else
      let next := scan key tail
      (next.1 + 1, matched.2 + 1 + next.2)

/-- A successful scan uses the position of the first occurrence. -/
theorem scan_rank (key : Key) (fields : List Key) :
    (scan key fields).1 = fields.idxOf key := by
  induction fields with
  | nil => rfl
  | cons head tail ih =>
    cases hc : (compare key head).1 with
    | false =>
      have h : head ≠ key := fun e => by
        have he := (compare_eq key head).2 e.symm
        rw [hc] at he
        contradiction
      simp [scan, hc, h, ih]
    | true =>
      have h : head = key := ((compare_eq key head).1 hc).symm
      subst head
      simp [scan, hc]

/-- A scan through the candidate list has a quadratic word-size bound
in the number of fields and the size of its query key. -/
theorem scan_le (key : Key) (fields : List Key) :
    (scan key fields).2 ≤ fields.length * (key.length + 2) + 1 := by
  induction fields with
  | nil => simp [scan]
  | cons head tail ih =>
    have hcmp := compare_le key head
    cases hc : (compare key head).1 <;> simp [scan, hc, Nat.succ_mul] <;> omega

/-- Expose the two binary wire keys per gate in circuit order. -/
def fields (gates : List WirePair) : List Key :=
  gates.flatMap fun g => [g.1, g.2]

/-- Each gate contributes exactly two input fields. -/
theorem field_length (gates : List WirePair) : (fields gates).length = 2 * gates.length := by
  induction gates with
  | nil => rfl
  | cons head tail ih =>
    change (fields tail).length + 2 = 2 * (tail.length + 1)
    omega

/-- Serialize one key using one marker per bit and a false terminator. -/
def keyCode : Key → List Bool
  | [] => [false]
  | b :: bs => true :: b :: keyCode bs

/-- Serialize the original binary wire fields without expanding addresses. -/
def inputCode (gates : List WirePair) : List Bool :=
  (fields gates).flatMap keyCode

/-- The serialized key contains at least one symbol for each source bit
and for the terminator. -/
theorem key_size (key : Key) : (keyCode key).length = 2 * key.length + 1 := by
  induction key with
  | nil => rfl
  | cons b bs ih =>
    simp only [keyCode, List.length_cons, ih]
    omega

/-- Every key position receives a width-bounded address, and the number
of available slots is at most twice the gate count. -/
def normalize (gates : List WirePair) : ℕ × List (ℕ × ℕ) :=
  let all := fields gates
  (all.length, gates.map fun gate => ((scan gate.1 all).1, (scan gate.2 all).1))

/-- The inverse lookup for a normalized slot uses the original wire
field table. Only first-occurrence slots are used by gates. -/
def recover (gates : List WirePair) (i : ℕ) : Option Key :=
  (fields gates)[i]?

/-- The first occurrence is within the normalized register and
decodes back to the exact original key. -/
theorem rank_recover (gates : List WirePair) {key : Key} (h : key ∈ fields gates) :
    (scan key (fields gates)).1 < (normalize gates).1 ∧
      recover gates (scan key (fields gates)).1 = some key := by
  rw [scan_rank]
  exact ⟨List.idxOf_lt_length_of_mem h, List.getElem?_idxOf h⟩

/-- Gate order and count are unchanged by renumbering. -/
theorem normalize_count (gates : List WirePair) : (normalize gates).2.length = gates.length := by
  simp [normalize]

/-- There are exactly two available normalized slots per gate. -/
theorem normalize_width (gates : List WirePair) : (normalize gates).1 = 2 * gates.length :=
  field_length gates

/-- The normalized slots actually used by wires are their first occurrences. -/
def IsUsed (gates : List WirePair) (i : Fin (normalize gates).1) : Prop :=
  (scan ((fields gates)[i.val]'i.isLt) (fields gates)).1 = i.val

/-- Active binary wire keys correspond bijectively to the occupied
normalized slots. A repeated field at a later position leaves that
slot unused. -/
def activeEquiv (gates : List WirePair) :
    {key : Key // key ∈ fields gates} ≃ {i : Fin (normalize gates).1 // IsUsed gates i} where
  toFun key := by
    let i : Fin (normalize gates).1 := ⟨(scan key.val (fields gates)).1, (rank_recover gates key.prop).1⟩
    have h : (fields gates)[i.val]'i.isLt = key.val := by
      have hget := (rank_recover gates key.prop).2
      unfold recover at hget
      exact Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans hget)
    exact ⟨i, by unfold IsUsed; rw [h]⟩
  invFun slot := ⟨(fields gates)[slot.val.val]'slot.val.isLt, List.getElem_mem _⟩
  left_inv key := by
    apply Subtype.ext
    have h : recover gates (scan key.val (fields gates)).1 = some key.val :=
      (rank_recover gates key.prop).2
    unfold recover at h
    rw [List.getElem?_eq_getElem (rank_recover gates key.prop).1] at h
    exact Option.some.inj h
  right_inv slot := by
    apply Subtype.ext
    apply Fin.ext
    exact slot.prop

/-- The fixed dictionary incurs a scan for each input field. -/
def scanWork (candidates : List Key) (queries : List Key) : ℕ :=
  (queries.map fun key => (scan key candidates).2).sum

/-- The model counts word comparisons and list scans, with no
dependence on the numeric value of any binary label. -/
theorem work_le (candidates queries : List Key) :
    scanWork candidates queries ≤ ((queries.flatMap keyCode).length) * (2 * candidates.length + 1) := by
  induction queries with
  | nil => simp [scanWork]
  | cons key rest ih =>
    have hc := scan_le key candidates
    have hm : key.length + 2 ≤ 2 * (keyCode key).length := by
      rw [key_size]
      omega
    have hb := Nat.mul_le_mul_left candidates.length hm
    have hnonempty : 1 ≤ (keyCode key).length := by simp [key_size]
    have hkey : (scan key candidates).2 ≤ (keyCode key).length * (2 * candidates.length + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      calc
        _ ≤ candidates.length * (key.length + 2) + 1 := hc
        _ ≤ candidates.length * (2 * (keyCode key).length) + (keyCode key).length :=
          Nat.add_le_add hb hnonempty
        _ = _ := by
          simp only [Nat.mul_assoc, Nat.mul_comm]
    simpa only [scanWork, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Nat.add_mul]
      using Nat.add_le_add hkey ih

/-- The self-table has at most one field for each input terminator. -/
theorem field_count_le (fields : List Key) : fields.length ≤ (fields.flatMap keyCode).length := by
  induction fields with
  | nil => simp
  | cons key tail ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, key_size]
    omega

/-- The counted normalization pass has a quadratic bound in the
actual serialized binary wire input length. -/
theorem normalize_work_le (gates : List WirePair) :
    scanWork (fields gates) (fields gates) ≤
      (inputCode gates).length * (2 * (inputCode gates).length + 1) := by
  refine Nat.le_trans (work_le _ _) (Nat.mul_le_mul_left _ ?_)
  have h := field_count_le (fields gates)
  unfold inputCode
  omega

/-- Decode least-significant-bit-first binary keys. -/
def decode : Key → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (decode bs)

/-- The standard canonical binary encoding decodes to its exact
numeric address. -/
theorem decode_bits (n : ℕ) : decode n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [decode]
  | bit b n h ih => simp [Nat.bits_append_bit n b h, decode, ih]

/-- Equal standard wire keys have equal original numeric addresses. -/
theorem bits_injective : Function.Injective Nat.bits := by
  intro m n h
  simpa only [decode_bits] using congrArg decode h

/-- With standard binary matrix wire labels, slot recovery returns
the original numeric wire handle exactly. -/
theorem recover_bits (gates : List WirePair) (n : ℕ) (h : n.bits ∈ fields gates) :
    (recover gates (scan n.bits (fields gates)).1).map decode = some n := by
  rw [(rank_recover gates h).2]
  simp [decode_bits]

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
