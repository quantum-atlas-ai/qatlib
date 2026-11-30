/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.LifoAllocator

@[expose] public section


open Qatlib.Concepts.GateVocabulary.FiniteGateDescription

open Qatlib.Foundations.PureStateMath Qatlib.Concepts.MatrixAccess.MatrixBackend.LifoAllocator
set_option autoImplicit false

/-! Independent consumers of the generic ownership/event bridge. Outcomes are
symbolic branches; no Born law or Python exception rollback is asserted. -/
namespace QatlibTests.LifoAllocatorRegression
open HCNativeAllocatorState

/-- Arbitrary allocation batches preserve the exact live/free partition and
return an injective live frame fresh relative to all caller-owned slots. -/
theorem generic_owned_allocation (width : ℕ) (s : HCNativeAllocatorState)
    (hs : s.WellFormed) :
    (allocateMany width s).1.WellFormed ∧
    (allocateMany width s).2.Nodup ∧
    (∀ x, x ∈ (allocateMany width s).2 → x ∈ (allocateMany width s).1.live) ∧
    (∀ x, x ∈ (allocateMany width s).2 → x ∉ s.live) ∧
    (∀ x, x ∈ s.live → x ∈ (allocateMany width s).1.live) :=
  allocateMany_spec width s hs

/-- Successful release preserves exact ownership using only the input invariant and the actual returned state. -/
theorem generic_successful_release (slots : List ℕ) (s t : HCNativeAllocatorState)
    (hs : s.WellFormed) (h : releaseMany slots s = some t) :
    t.live.Nodup ∧ t.free.Nodup ∧
    (∀ x, x ∈ t.live → x ∉ t.free) ∧
    (∀ x, x ∈ t.live ∨ x ∈ t.free → x < t.next) ∧
    (∀ x, x < t.next → x ∈ t.live ∨ x ∈ t.free) := by
  have ht := releaseMany_wellFormed slots s hs t h
  exact ⟨ht.live_nodup, ht.free_nodup, ht.separate, ht.bounded, ht.complete⟩

/-- Entire successful event programs preserve ownership at all list lengths. -/
theorem generic_program_ownership (ops : List HCNativeAllocatorOp)
    (s t : HCNativeAllocatorState) (hs : s.WellFormed) (es : List HCNativeEvent)
    (h : executeAllocatorOps ops s = some (t, es)) : t.WellFormed :=
  executeAllocatorOps_wellFormed ops s t hs es h

/-- The existing event bill now consumes the actual executor's returned trace,
not a separately supplied list with assumed resource values. -/
theorem generic_program_net (ops : List HCNativeAllocatorOp)
    (s t : HCNativeAllocatorState) (es : List HCNativeEvent)
    (h : executeAllocatorOps ops s = some (t, es)) :
    (hcNativeBill es).net = (t.live.length : ℤ) - (s.live.length : ℤ) :=
  executeAllocatorOps_net ops s t es h

/-- Successful guarded relabeling supplies real owned, distinct physical CX
wires rather than merely a coordinate-table lookup. -/
theorem generic_gate_sound (s : HCNativeAllocatorState) (frame : List ℕ)
    (g physical : FiniteGateCode) (h : ownedFrameGate s frame g = some physical) :
    frame.Nodup ∧ (∀ x ∈ frame, x ∈ s.live) ∧
    frameGate frame g = some physical ∧ allocatorGateOwned s physical := by
  rcases ownedFrameGate_sound s frame g physical h with ⟨hf, he, hp⟩
  exact ⟨hf.1, hf.2, he, hp⟩

/-- The finite allocator and event interpreter preserve the stated exact invariant under the displayed source hypotheses. -/
theorem measure_dead_rejected (s : HCNativeAllocatorState) (slot : ℕ) (b : Bool)
    (h : slot ∉ s.live) : executeAllocatorOp (.measure slot b) s = none := by
  simp [executeAllocatorOp, h]

/-- The actual release program satisfies the stated ownership, rejection or stack-order property under the displayed hypotheses. -/
theorem double_release_rejected (s : HCNativeAllocatorState) (hs : s.WellFormed) (slot : ℕ) :
    releaseMany [slot, slot] s = none := by
  by_cases hm : slot ∈ s.live
  · simp [releaseMany, releaseOne, hm, hs.live_nodup.not_mem_erase]
  · simp [releaseMany, releaseOne, hm]

/-- The finite allocator and event interpreter preserve the stated exact invariant under the displayed source hypotheses. -/
theorem cx_alias_rejected (s : HCNativeAllocatorState) (slot : ℕ) :
    ownedFrameGate s [slot] (.cx 0 0) = none := by
  simp [ownedFrameGate, frameGate, frameAddress, allocatorGateOwned]

/-- The finite address relabeling or guarded gate operation satisfies its displayed ownership and rejection contract. -/
theorem gate_dead_frame_rejected :
    executeAllocatorOp (.gate [9] (.h 0)) empty = none := by decide

/-- The finite address relabeling or guarded gate operation satisfies its displayed ownership and rejection contract. -/
theorem noninjective_frame_rejected :
    executeAllocatorOp (.gate [0, 0] (.h 0)) ⟨[0], [], 1⟩ = none := by decide

/-- The actual allocator satisfies the stated ownership and returned-frame property, including the displayed LIFO order where applicable. -/
theorem fresh_allocation_matches_python :
    allocateMany 3 empty = (⟨[2, 1, 0], [], 3⟩, [0, 1, 2]) := by decide

/-- The actual release program satisfies the stated ownership, rejection or stack-order property under the displayed hypotheses. -/
theorem release_order_matches_python :
    releaseMany [1, 2] ⟨[2, 1, 0], [], 3⟩ = some ⟨[0], [2, 1], 3⟩ := by decide

/-- The finite allocator and event interpreter preserve the stated exact invariant under the displayed source hypotheses. -/
theorem reuse_order_matches_python :
    allocateMany 2 ⟨[0], [2, 1], 3⟩ = (⟨[1, 2, 0], [], 3⟩, [2, 1]) := by decide

/-- Unguarded frameWord is intentionally just a coordinate table. -/
theorem canonical_frame_relabel :
    frameWord [10, 11] [.cx 1 0, .h 0, .tdg 1] = some [.cx 11 10, .h 10, .tdg 11] := by decide

/-- The finite address relabeling or guarded gate operation satisfies its displayed ownership and rejection contract. -/
theorem canonical_frame_rejects_missing : frameWord [10] [.cx 1 0] = none := by decide

private def reuseProgram : List HCNativeAllocatorOp :=
  [.allocate 3, .release [1, 2], .allocate 2,
   .gate [2, 1] (.cx 0 1), .measure 2 true, .release [1, 2, 0]]

private def reuseEvents : List HCNativeEvent :=
  [.zero 0, .zero 1, .zero 2, .discard 1, .discard 2, .zero 2, .zero 1,
   .gate (.cx 2 1), .measure 2 true, .discard 1, .discard 2, .discard 0]

/-- A real allocator-produced trace includes addressed gates and a measured
symbolic branch between LIFO reuse and the final ordinary release. -/
private theorem executed_reuse_trace :
    executeAllocatorOps reuseProgram empty = some (⟨[], [0, 2, 1], 3⟩, reuseEvents) := by decide

/-- The finite allocator and event interpreter preserve the stated exact invariant under the displayed source hypotheses. -/
theorem executed_reuse_final_partition :
    (⟨[], [0, 2, 1], 3⟩ : HCNativeAllocatorState).WellFormed :=
  executeAllocatorOps_wellFormed reuseProgram empty _ empty_wellFormed reuseEvents executed_reuse_trace

/-- The bill of the stated actual finite event trace satisfies the displayed exact live-count accounting identity. -/
private theorem executed_reuse_bill :
    hcNativeBill reuseEvents = ⟨1, 5, 1, 5, 0, 0, 3⟩ := by decide

/-- The bill of the stated actual finite event trace satisfies the displayed exact live-count accounting identity. -/
theorem concrete_event_bill : hcNativeBill allocatorBridgeEvents = ⟨0, 5, 0, 5, 0, 0, 3⟩ := by decide

#print axioms generic_owned_allocation
#print axioms generic_successful_release
#print axioms generic_program_ownership
#print axioms generic_program_net
#print axioms generic_gate_sound
#print axioms measure_dead_rejected
#print axioms double_release_rejected
#print axioms cx_alias_rejected
#print axioms executed_reuse_final_partition

end QatlibTests.LifoAllocatorRegression
