/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockWireMap
public import Qatlib.Papers.AdiabEquiv04.MainResults.IdleWireState

@[expose] public section

/-!
# Exact restoration of basis coordinates after wire renumbering

A normalized basis configuration restores each original active wire
from its first-occurrence slot and each omitted wire as zero. With
unused slots also fixed at zero, this matching preserves the exact
matrix entries of every gate in the source circuit.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- A normalized slot identifies at most one original numeric wire. -/
theorem slot_inj (table : List WirePair) {p q : ℕ}
    (hp : p.bits ∈ fields table) (hq : q.bits ∈ fields table)
    (h : slot table p hp = slot table q hq) : p = q := by
  have hl := slot_recovers table p hp
  have hr := slot_recovers table q hq
  rw [h, hr] at hl
  exact Option.some.inj hl.symm

/-- A basis match agrees on the active addresses and fixes all unused
coordinates, on both sides, to zero. -/
structure BasisMatch {n : ℕ} (table : List WirePair) (src : CompBasis n)
    (dst : CompBasis (normalize table).1) : Prop where
  active : ∀ (q : Fin n) (h : q.val.bits ∈ fields table), src q = dst (slot table q.val h)
  sourceIdle : ∀ q : Fin n, q.val.bits ∉ fields table → src q = 0
  targetIdle : ∀ i : Fin (normalize table).1,
    (∀ (q : Fin n) (h : q.val.bits ∈ fields table), slot table q.val h ≠ i) → dst i = 0

/-- Restore the original basis configuration using the wire table's
normalized address map. The values of source idle wires are zero. -/
def restoreBasis {n : ℕ} (table : List WirePair) (dst : CompBasis (normalize table).1) :
    CompBasis n :=
  fun q => if h : q.val.bits ∈ fields table then dst (slot table q.val h) else 0

/-- The restoration operation implements the basis matching relation
when all unused normalized slots are zero. -/
theorem restore_matches {n : ℕ} (table : List WirePair) (dst : CompBasis (normalize table).1)
    (hIdle : ∀ i : Fin (normalize table).1,
      (∀ (q : Fin n) (h : q.val.bits ∈ fields table), slot table q.val h ≠ i) → dst i = 0) :
    BasisMatch table (restoreBasis (n := n) table dst) dst := by
  constructor
  · intro q h
    simp [restoreBasis, h]
  · intro q h
    simp [restoreBasis, h]
  · exact hIdle

/-- The gate's exact matrix coefficient agrees after renumbering
both basis configurations, including its spectator-wire test. -/
theorem gate_entry_match {n L : ℕ} (gates : GateSeq n) (l : Fin L) (x y : CompBasis n)
    (x' y' : CompBasis (normalize (gateKeys L gates)).1)
    (hx : BasisMatch (gateKeys L gates) x x') (hy : BasisMatch (gateKeys L gates) y y') :
    gateMatrix (gates l) x y = gateMatrix (normalizedGate gates l) x' y' := by
  let table := gateKeys L gates
  let g := gates l
  let f := normalizedGate gates l
  have hi := (gate_fields gates l).1
  have hj := (gate_fields gates l).2
  have hxi : x g.i = x' f.i := hx.active g.i hi
  have hxj : x g.j = x' f.j := hx.active g.j hj
  have hyi : y g.i = y' f.i := hy.active g.i hi
  have hyj : y g.j = y' f.j := hy.active g.j hj
  have hs : (∀ q : Fin n, q ≠ g.i → q ≠ g.j → x q = y q) ↔
      (∀ k : Fin (normalize table).1, k ≠ f.i → k ≠ f.j → x' k = y' k) := by
    constructor
    · intro h k hki hkj
      by_cases hUsed : ∃ (q : Fin n) (hq : q.val.bits ∈ fields table), slot table q.val hq = k
      · obtain ⟨q, hq, hs⟩ := hUsed
        have hqi : q ≠ g.i := by
          intro eq
          subst q
          exact hki hs.symm
        have hqj : q ≠ g.j := by
          intro eq
          subst q
          exact hkj hs.symm
        rw [← hs, ← hx.active q hq, ← hy.active q hq]
        exact h q hqi hqj
      · have hNot (q : Fin n) (hq : q.val.bits ∈ fields table) : slot table q.val hq ≠ k :=
          fun heq => hUsed ⟨q, hq, heq⟩
        rw [hx.targetIdle k hNot, hy.targetIdle k hNot]
    · intro h q hqi hqj
      by_cases hq : q.val.bits ∈ fields table
      · rw [hx.active q hq, hy.active q hq]
        refine h (slot table q.val hq) ?_ ?_
        · intro eq
          exact hqi (Fin.ext (slot_inj table hq hi eq))
        · intro eq
          exact hqj (Fin.ext (slot_inj table hq hj eq))
      · rw [hx.sourceIdle q hq, hy.sourceIdle q hq]
  change (if ∀ q : Fin n, q ≠ g.i → q ≠ g.j → x q = y q
      then g.W (x g.i, x g.j) (y g.i, y g.j) else 0) =
    (if ∀ k : Fin (normalize table).1, k ≠ f.i → k ≠ f.j → x' k = y' k
      then g.W (x' f.i, x' f.j) (y' f.i, y' f.j) else 0)
  by_cases h : ∀ q : Fin n, q ≠ g.i → q ≠ g.j → x q = y q
  · rw [ite_eq_left h, ite_eq_left (hs.mp h), hxi, hxj, hyi, hyj]
  · have h' : ¬ ∀ k : Fin (normalize table).1, k ≠ f.i → k ≠ f.j → x' k = y' k :=
      fun h' => h (hs.mpr h')
    rw [ite_eq_right h, ite_eq_right h']

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
