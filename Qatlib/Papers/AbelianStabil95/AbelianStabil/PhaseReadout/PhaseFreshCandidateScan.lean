/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshCandidateWindow
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshScanChoice
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshCandidates

@[expose] public section

/-!
# Addressed scan of the fixed rational candidates

[Kitaev1995], Theorem 1. Every scheduled pair is tested. Computing from
the tail and giving the current successful test priority implements
the first-hit order of the rational reconstruction.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Every candidate is tested at actual addresses and passes its hit
to the addressed priority selection stage. -/
def phaseFreshCandidateScan {n : ℕ} (w : ℕ) (y M B : List (Fin n)) (z one : Fin n) :
    List (PhaseContinuantAddresses n) → PhaseFreshBlock n PhaseScanAddresses
  | [] => ⟨n, .empty n, ⟨z, [], []⟩⟩
  | c :: cs =>
    let a := phaseFreshCandidateScan w y M B z one cs
    let p := c.1.map a.lift
    let q := c.2.map a.lift
    let b := phaseFreshCandidateWindow (y.map a.lift) (M.map a.lift) (B.map a.lift) p q
      (a.lift z) (a.lift one)
    let t := phaseFreshScanChoice w b.outputs (p.map b.lift) (q.map b.lift) (a.outputs.lift b)
      (b.lift (a.lift z))
    ⟨t.size, a.program.then (b.program.then t.program), t.outputs⟩

set_option maxHeartbeats 550000 in
/-- The physical scan returns precisely the hit, numerator, and
denominator produced by the original fixed Boolean scan. Its
number of assigned wires equals the Boolean ledger. -/
theorem phase_fresh_candidate_scan_spec {n : ℕ} (w : ℕ) (y M B : List (Fin n)) (z one : Fin n)
    (cs : List (PhaseContinuantAddresses n)) (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let a := phaseFreshCandidateScan w y M B z one cs
    let s := bitCandidateScan w (phaseReadWires x y) (phaseReadWires x M) (phaseReadWires x B)
      (cs.map (phaseReadCandidate x))
    a.size = n+s.gates ∧ phaseReadScan (a.program.run x) a.outputs s.gates = s := by
  induction cs with
  | nil => simp [phaseFreshCandidateScan, bitCandidateScan, phaseReadScan, PhaseFreshProgram.run, phaseReadWires, hz]
  | cons c cs ih =>
    let a := phaseFreshCandidateScan w y M B z one cs
    let u := a.program.run x
    let p := c.1.map a.lift
    let q := c.2.map a.lift
    let b := phaseFreshCandidateWindow (y.map a.lift) (M.map a.lift) (B.map a.lift) p q
      (a.lift z) (a.lift one)
    let v := b.program.run u
    let d := (a.outputs.lift b)
    let t := phaseFreshScanChoice w b.outputs (p.map b.lift) (q.map b.lift) d (b.lift (a.lift z))
    let Y := phaseReadWires x y
    let N := phaseReadWires x M
    let U := phaseReadWires x B
    let P := phaseReadWires x c.1
    let Q := phaseReadWires x c.2
    let old := bitCandidateScan w Y N U (cs.map (phaseReadCandidate x))
    let test := permutationCandidateBitTest Y N U P Q
    let cost := test.2+6*w+1+old.gates
    have huz : u (a.lift z) = false := (phase_fresh_block_lift_value a x z).trans hz
    have huo : u (a.lift one) = true := (phase_fresh_block_lift_value a x one).trans hone
    have hvz : v (b.lift (a.lift z)) = false := (phase_fresh_block_lift_value b u _).trans huz
    obtain ⟨ha, hold⟩ := ih
    change a.size = n+old.gates at ha
    change phaseReadScan u a.outputs old.gates = old at hold
    obtain ⟨hb, hh⟩ := phase_fresh_candidate_window_spec (y.map a.lift) (M.map a.lift) (B.map a.lift)
      p q (a.lift z) (a.lift one) u huz huo
    have hup : phaseReadWires u p = P := phase_fresh_read_lift a x c.1
    have huq : phaseReadWires u q = Q := phase_fresh_read_lift a x c.2
    rw [phase_fresh_read_lift a x y, phase_fresh_read_lift a x M, phase_fresh_read_lift a x B, hup, huq] at hb hh
    change b.size = a.size+test.2 at hb
    change v b.outputs = test.1 at hh
    have hvp : phaseReadWires v (p.map b.lift) = P := (phase_fresh_read_lift b u p).trans hup
    have hvq : phaseReadWires v (q.map b.lift) = Q := (phase_fresh_read_lift b u q).trans huq
    have htail : phaseReadScan v d old.gates = old := (phase_read_scan_lift a.outputs b u old.gates).trans hold
    have ht₀ := congrArg PhaseScan.found htail
    change (phaseReadScan v d 0).found = old.found at ht₀
    have ht₁ := congrArg PhaseScan.numerator htail
    change (phaseReadScan v d 0).numerator = old.numerator at ht₁
    have ht₂ := congrArg PhaseScan.denominator htail
    change (phaseReadScan v d 0).denominator = old.denominator at ht₂
    obtain ⟨ht, hc⟩ := phase_fresh_scan_choice_spec w b.outputs (p.map b.lift) (q.map b.lift)
      d (b.lift (a.lift z)) v hvz
    change t.size = b.size+6*w+1 at ht
    change phaseReadScan (t.program.run v) t.outputs 0 =
      ⟨v b.outputs || (phaseReadScan v d 0).found,
        phaseBitMux (v b.outputs) w (phaseReadWires v (p.map b.lift)) (phaseReadScan v d 0).numerator,
        phaseBitMux (v b.outputs) w (phaseReadWires v (q.map b.lift)) (phaseReadScan v d 0).denominator, 0⟩ at hc
    rw [hh, hvp, hvq, ht₀, ht₁, ht₂] at hc
    constructor
    · change t.size = n+cost
      dsimp only [cost]
      omega
    · change phaseReadScan ((a.program.then (b.program.then t.program)).run x) t.outputs cost =
        ⟨test.1 || old.found, phaseBitMux test.1 w P old.numerator,
          phaseBitMux test.1 w Q old.denominator, cost⟩
      rw [phase_fresh_then_run, phase_fresh_then_run]
      exact congrArg (fun s : PhaseScan => { s with gates := cost }) hc

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
