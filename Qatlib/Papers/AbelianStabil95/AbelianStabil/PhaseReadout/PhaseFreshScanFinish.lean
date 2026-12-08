/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshComparisons
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshScanChoice
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationPhaseBoolean

@[expose] public section

/-!
# Addressed selection of the wraparound zero phase

[Kitaev1995], Theorem 1. Two inclusive endpoint comparisons recognize
the zero phase across the periodic boundary. Their combined result
selects the canonical numerator and denominator or retains the scan.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- A single fresh OR wire, retaining both input bits. -/
def phaseFreshOrPair {n : ℕ} (a b : Fin n) : PhaseFreshBlock n Fin :=
  ⟨n+1, (PhaseFreshProgram.empty n).push (.binary .or a b), Fin.last n⟩

/-- The new wire reads the OR of the two earlier positions. -/
theorem phase_fresh_or_pair_spec {n : ℕ} (a b : Fin n) (x : Reg n) :
    let p := phaseFreshOrPair a b
    p.size = n+1 ∧ p.program.run x p.outputs = (x a || x b) := by
  simp [phaseFreshOrPair, PhaseFreshProgram.run, PhaseFreshGate.eval, PhaseBoolBinary.eval]

/-- Applies the endpoint comparisons and gives the canonical zero
pair priority over the scan result. -/
def phaseFreshScanFinish {n : ℕ} (w : ℕ) (y edge : List (Fin n)) (old : PhaseScanAddresses n)
    (z one : Fin n) : PhaseFreshBlock n PhaseScanAddresses :=
  let a := phaseFreshCompareWords ⟨false, y, [one]⟩ z one
  let b := phaseFreshCompareWords ⟨false, edge.map a.lift, y.map a.lift⟩ (a.lift z) (a.lift one)
  let r := phaseFreshOrPair (b.lift a.outputs) b.outputs
  let u := r.lift (b.lift (a.lift one))
  let t := phaseFreshScanChoice w r.outputs [] [u] (((old.lift a).lift b).lift r)
    (r.lift (b.lift (a.lift z)))
  ⟨t.size, a.program.then (b.program.then (r.program.then t.program)), t.outputs⟩

set_option maxHeartbeats 550000 in
/-- The actual endpoint stage reproduces the original Boolean
finish, including the newly counted work and the result ledger. -/
theorem phase_fresh_scan_finish_spec {n : ℕ} (w : ℕ) (y edge : List (Fin n)) (old : PhaseScanAddresses n)
    (z one : Fin n) (x : Reg n) (spent : ℕ) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshScanFinish w y edge old z one
    let s := phaseBitFinish w (phaseReadWires x y) (phaseReadWires x edge) (phaseReadScan x old spent)
    p.size+spent = n+s.gates ∧ phaseReadScan (p.program.run x) p.outputs s.gates = s := by
  let a := phaseFreshCompareWords ⟨false, y, [one]⟩ z one
  let u := a.program.run x
  let b := phaseFreshCompareWords ⟨false, edge.map a.lift, y.map a.lift⟩ (a.lift z) (a.lift one)
  let v := b.program.run u
  let r := phaseFreshOrPair (b.lift a.outputs) b.outputs
  let m := r.program.run v
  let O := r.lift (b.lift (a.lift one))
  let Z := r.lift (b.lift (a.lift z))
  let tail := ((old.lift a).lift b).lift r
  let t := phaseFreshScanChoice w r.outputs [] [O] tail Z
  let σ := phaseReadScan x old spent
  let lo := phaseBitLe (phaseReadWires x y) [true]
  let hi := phaseBitLe (phaseReadWires x edge) (phaseReadWires x y)
  let cost := spent+lo.2+hi.2+6*w+2
  have huz : u (a.lift z) = false := (phase_fresh_block_lift_value a x z).trans hz
  have huo : u (a.lift one) = true := (phase_fresh_block_lift_value a x one).trans hone
  have hvz : v (b.lift (a.lift z)) = false := (phase_fresh_block_lift_value b u _).trans huz
  have hvo : v (b.lift (a.lift one)) = true := (phase_fresh_block_lift_value b u _).trans huo
  have hmz : m Z = false := (phase_fresh_block_lift_value r v _).trans hvz
  have hmo : m O = true := (phase_fresh_block_lift_value r v _).trans hvo
  have hL : phaseReadComparison x ⟨false, y, [one]⟩ = lo := by
    change phaseBitLe (phaseReadWires x y) [x one] = lo
    rw [hone]
  obtain ⟨ha, hlow⟩ := phase_fresh_compare_words_spec ⟨false, y, [one]⟩ z one x hz hone
  rw [hL] at ha hlow
  have hH : phaseReadComparison u ⟨false, edge.map a.lift, y.map a.lift⟩ = hi :=
    phase_read_comparison_lift ⟨false, edge, y⟩ a x
  obtain ⟨hb, hhigh⟩ := phase_fresh_compare_words_spec ⟨false, edge.map a.lift, y.map a.lift⟩
    (a.lift z) (a.lift one) u huz huo
  rw [hH] at hb hhigh
  change a.size = n+lo.2 at ha
  change u a.outputs = lo.1 at hlow
  change b.size = a.size+hi.2 at hb
  change v b.outputs = hi.1 at hhigh
  obtain ⟨hr, hor⟩ := phase_fresh_or_pair_spec (b.lift a.outputs) b.outputs v
  change r.size = b.size+1 at hr
  change m r.outputs = (v (b.lift a.outputs) || v b.outputs) at hor
  have hlow' : v (b.lift a.outputs) = lo.1 := (phase_fresh_block_lift_value b u _).trans hlow
  rw [hlow', hhigh] at hor
  have hold : phaseReadScan m tail spent = σ :=
    (phase_read_scan_lift ((old.lift a).lift b) r v spent).trans
      ((phase_read_scan_lift (old.lift a) b u spent).trans (phase_read_scan_lift old a x spent))
  have hf := congrArg PhaseScan.found hold
  change (phaseReadScan m tail 0).found = σ.found at hf
  have hN := congrArg PhaseScan.numerator hold
  change (phaseReadScan m tail 0).numerator = σ.numerator at hN
  have hD := congrArg PhaseScan.denominator hold
  change (phaseReadScan m tail 0).denominator = σ.denominator at hD
  obtain ⟨ht, hsel⟩ := phase_fresh_scan_choice_spec w r.outputs [] [O] tail Z m hmz
  change t.size = r.size+6*w+1 at ht
  change phaseReadScan (t.program.run m) t.outputs 0 =
    ⟨m r.outputs || (phaseReadScan m tail 0).found,
      phaseBitMux (m r.outputs) w [] (phaseReadScan m tail 0).numerator,
      phaseBitMux (m r.outputs) w [m O] (phaseReadScan m tail 0).denominator, 0⟩ at hsel
  rw [hor, hmo, hf, hN, hD] at hsel
  constructor
  · change t.size+spent = n+cost
    dsimp only [cost]
    omega
  · change phaseReadScan ((a.program.then (b.program.then (r.program.then t.program))).run x) t.outputs cost =
      phaseBitFinish w (phaseReadWires x y) (phaseReadWires x edge) σ
    rw [phase_fresh_then_run, phase_fresh_then_run, phase_fresh_then_run]
    exact congrArg (fun s : PhaseScan => { s with gates := cost }) hsel

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
