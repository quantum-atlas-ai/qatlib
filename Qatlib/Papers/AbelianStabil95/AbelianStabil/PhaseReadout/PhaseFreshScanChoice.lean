/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMux

@[expose] public section

/-!
# Addressed priority selection of a rational candidate

[Kitaev1995], Theorem 1. A checked candidate takes precedence over the
rest of the scan. An OR combines the hit bits and two fixed-width
multiplexers select the associated numerator and denominator.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Physical addresses of the found bit and the two selected words. -/
structure PhaseScanAddresses (n : ℕ) where
  found : Fin n
  numerator : List (Fin n)
  denominator : List (Fin n)

/-- Reads the three physical registers and attaches the work ledger. -/
def phaseReadScan {n : ℕ} (x : Reg n) (p : PhaseScanAddresses n) (gates : ℕ) : PhaseScan :=
  ⟨x p.found, phaseReadWires x p.numerator, phaseReadWires x p.denominator, gates⟩

/-- Keeps the same scan results when adding more work to the register. -/
def PhaseScanAddresses.lift {n : ℕ} {F : ℕ → Type} (p : PhaseScanAddresses n) (q : PhaseFreshBlock n F) :
    PhaseScanAddresses q.size :=
  ⟨q.lift p.found, p.numerator.map q.lift, p.denominator.map q.lift⟩

/-- Reading the older scan registers after the added work is unchanged. -/
theorem phase_read_scan_lift {n : ℕ} {F : ℕ → Type} (p : PhaseScanAddresses n) (q : PhaseFreshBlock n F)
    (x : Reg n) (gates : ℕ) :
    phaseReadScan (q.program.run x) (p.lift q) gates = phaseReadScan x p gates := by
  simp only [phaseReadScan, PhaseScanAddresses.lift, phase_fresh_block_lift_value, phase_fresh_read_lift]

/-- A test-and-select stage on the actual addressed flag and words. -/
def phaseFreshScanChoice {n : ℕ} (w : ℕ) (h : Fin n) (p q : List (Fin n))
    (tail : PhaseScanAddresses n) (z : Fin n) : PhaseFreshBlock n PhaseScanAddresses :=
  let a := phaseFreshMux w p tail.numerator z h
  let b := phaseFreshMux w (q.map a.lift) (tail.denominator.map a.lift) (a.lift z) (a.lift h)
  let gh := b.lift (a.lift h)
  let gt := b.lift (a.lift tail.found)
  ⟨b.size+1, (a.program.then b.program).push (.binary .or gh gt), ⟨Fin.last b.size,
    (a.outputs.map b.lift).map Fin.castSucc, b.outputs.map Fin.castSucc⟩⟩

/-- Lifting a word through a last assignment preserves its old values. -/
private theorem phase_read_after_snoc {n : ℕ} (x : Reg n) (b : Bool) (ws : List (Fin n)) :
    phaseReadWires (Fin.snoc x b) (ws.map Fin.castSucc) = phaseReadWires x ws := by
  unfold phaseReadWires
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact Fin.snoc_castSucc (α := fun _ => Bool) b x i

/-- The selection stage uses exactly six fresh wires per output
column and one further wire for the found flag. -/
theorem phase_fresh_scan_choice_spec {n : ℕ} (w : ℕ) (h : Fin n) (p q : List (Fin n))
    (tail : PhaseScanAddresses n) (z : Fin n) (x : Reg n) (hz : x z = false) :
    let t := phaseFreshScanChoice w h p q tail z
    let v := phaseReadScan x tail 0
    let s := phaseReadScan (t.program.run x) t.outputs 0
    t.size = n+6*w+1 ∧
      s = ⟨x h || v.found, phaseBitMux (x h) w (phaseReadWires x p) v.numerator,
        phaseBitMux (x h) w (phaseReadWires x q) v.denominator, 0⟩ := by
  let a := phaseFreshMux w p tail.numerator z h
  let u := a.program.run x
  let b := phaseFreshMux w (q.map a.lift) (tail.denominator.map a.lift) (a.lift z) (a.lift h)
  let v := b.program.run u
  let t := (a.program.then b.program).push (.binary .or (b.lift (a.lift h)) (b.lift (a.lift tail.found)))
  let f := v (b.lift (a.lift h)) || v (b.lift (a.lift tail.found))
  let P := phaseBitMux (x h) w (phaseReadWires x p) (phaseReadWires x tail.numerator)
  let Q := phaseBitMux (x h) w (phaseReadWires x q) (phaseReadWires x tail.denominator)
  have huz : u (a.lift z) = false := (phase_fresh_block_lift_value a x z).trans hz
  have huh : u (a.lift h) = x h := phase_fresh_block_lift_value a x h
  obtain ⟨ha, hA⟩ := phase_fresh_mux_spec w p tail.numerator z h x hz
  obtain ⟨hb, hB⟩ := phase_fresh_mux_spec w (q.map a.lift) (tail.denominator.map a.lift)
    (a.lift z) (a.lift h) u huz
  change a.size = n+3*w at ha
  change b.size = a.size+3*w at hb
  change phaseReadWires u a.outputs = P at hA
  change phaseReadWires v b.outputs = phaseBitMux (u (a.lift h)) w
    (phaseReadWires u (q.map a.lift)) (phaseReadWires u (tail.denominator.map a.lift)) at hB
  rw [huh, phase_fresh_read_lift, phase_fresh_read_lift] at hB
  change phaseReadWires v b.outputs = Q at hB
  have hdone : t.run x = (Fin.snoc v f : Reg (b.size+1)) := by
    simp only [t, PhaseFreshProgram.run, PhaseFreshGate.eval, PhaseBoolBinary.eval, phase_fresh_then_run]
    rfl
  have hf : f = (x h || x tail.found) := by
    change (v (b.lift (a.lift h)) || v (b.lift (a.lift tail.found))) = _
    have hp : v (b.lift (a.lift h)) = x h := (phase_fresh_block_lift_value b u _).trans huh
    have ht : v (b.lift (a.lift tail.found)) = x tail.found :=
      (phase_fresh_block_lift_value b u _).trans (phase_fresh_block_lift_value a x _)
    rw [hp, ht]
  constructor
  · change b.size+1 = n+6*w+1
    omega
  · change phaseReadScan (t.run x)
      ⟨Fin.last b.size, (a.outputs.map b.lift).map Fin.castSucc, b.outputs.map Fin.castSucc⟩ 0 =
      ⟨x h || x tail.found, P, Q, 0⟩
    rw [hdone]
    have hn : phaseReadWires v (a.outputs.map b.lift) = P :=
      (phase_fresh_read_lift b u a.outputs).trans hA
    simp only [phaseReadScan, Fin.snoc_last, phase_read_after_snoc, hn, hB, hf]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
