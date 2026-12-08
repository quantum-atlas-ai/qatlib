/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshCandidateScan
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshRationalCandidates
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshScanFinish
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedBoolean

@[expose] public section

/-!
# Physical fixed-shape permutation phase decoder

[Kitaev1995], Theorem 1. This word keeps the padded grid words while it
constructs the fixed candidate array, checks every window, and applies
the zero-phase endpoint correction. The work is the previously proved
Boolean ledger of the fixed decoder.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The full rational decoder uses the padded grid words already present
in the candidate registers, without copying the intermediate words. -/
def phaseFreshFixedDecoder {N : ℕ} (n : ℕ) (ys : List (Fin N)) (z one : Fin N) :
    PhaseFreshBlock N PhaseScanAddresses :=
  let w := (2*n+2)*(4*n+2+1)
  let M := permutationPhaseGridSize n
  let p := phaseFreshRationalRegisters n ys z one
  let B := phaseConstantWires (2^n : ℕ).bits (p.lift z) (p.lift one)
  let q := phaseFreshCandidateScan w p.outputs.measured p.outputs.gridSize B
    (p.lift z) (p.lift one) p.outputs.candidates
  let Z := q.lift (p.lift z)
  let O := q.lift (p.lift one)
  let edge := phaseConstantWires (M-1).bits Z O
  let t := phaseFreshScanFinish w (p.outputs.measured.map q.lift) edge q.outputs Z O
  ⟨t.size, p.program.then (q.program.then t.program), t.outputs⟩

/-- On a measured grid word, the fixed Euclidean schedule has the exact
work used by the decoder even when the active prefix is shorter. -/
private theorem phase_fixed_grid_digits_work (n : ℕ) (xs : List Bool)
    (hY : binomialBitValue xs < permutationPhaseGridSize n) (hy : xs.length ≤ 2*n+2) :
    let M := permutationPhaseGridSize n
    let k := 2*n+2
    let fuel := 4*n+2
    let a := phaseBitMux true k M.bits []
    let b := phaseBitMux true k xs []
    (phaseFixedDigits k fuel a b).2 = fuel*(14*k^2+18*k) := by
  let k := 2*n+2
  let fuel := 4*n+2
  let M := permutationPhaseGridSize n
  let a := phaseBitMux true k M.bits []
  let b := phaseBitMux true k xs []
  have hMw : M < 2^k := by
    unfold M permutationPhaseGridSize k
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hM : M.bits.length ≤ k := by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hMw
  have hpad (bs : List Bool) (hb : bs.length ≤ k) :
      binomialBitValue (phaseBitMux true k bs []) = binomialBitValue bs := by
    simpa only [ite_true] using phase_bit_mux_value true k bs [] hb (by simp)
  have ha : binomialBitValue a = M := (hpad M.bits hM).trans (binomial_bit_value_bits _)
  have hb : binomialBitValue b = binomialBitValue xs := hpad xs hy
  have hw : (euclidQuotients (binomialBitValue a) (binomialBitValue b)).length ≤ fuel := by
    have h := permutation_phase_candidate_count n (binomialBitValue xs) hY
    simp only [permutationPhaseCandidates, List.length_map, List.length_range] at h
    rw [ha, hb]
    change (euclidQuotients M (binomialBitValue xs)).length+1 ≤ 4*n+3 at h
    change (euclidQuotients M (binomialBitValue xs)).length ≤ 4*n+2
    omega
  exact (phase_fixed_digits_spec k fuel a b (by dsimp only [k]; omega)
    (phase_bit_mux_length ..) (phase_bit_mux_length ..) hw).2.2.2.2

set_option maxHeartbeats 750000 in
/-- The entire addressed decoder has exactly the fixed Boolean gate
ledger and produces its found, numerator, and denominator wires. -/
theorem phase_fresh_fixed_decoder_spec {N : ℕ} (n : ℕ) (ys : List (Fin N)) (z one : Fin N)
    (x : Reg N) (hz : x z = false) (hone : x one = true)
    (hY : binomialBitValue (phaseReadWires x ys) < permutationPhaseGridSize n) (hy : ys.length ≤ 2*n+2) :
    let p := phaseFreshFixedDecoder n ys z one
    let s := permutationPhaseFixedBoolean n (phaseReadWires x ys)
    p.size = N+s.gates ∧ phaseReadScan (p.program.run x) p.outputs s.gates = s := by
  let k := 2*n+2
  let fuel := 4*n+2
  let w := k*(fuel+1)
  let M := permutationPhaseGridSize n
  let p := phaseFreshRationalRegisters n ys z one
  let u := p.program.run x
  let B := phaseConstantWires (2^n : ℕ).bits (p.lift z) (p.lift one)
  let q := phaseFreshCandidateScan w p.outputs.measured p.outputs.gridSize B
    (p.lift z) (p.lift one) p.outputs.candidates
  let v := q.program.run u
  let Z := q.lift (p.lift z)
  let O := q.lift (p.lift one)
  let edge := phaseConstantWires (M-1).bits Z O
  let t := phaseFreshScanFinish w (p.outputs.measured.map q.lift) edge q.outputs Z O
  let a := phaseBitMux true k M.bits []
  let b := phaseBitMux true k (phaseReadWires x ys) []
  let E := phaseFixedDigits k fuel a b
  let C := phaseFixedCandidates w E.1
  let S := bitCandidateScan w b a (2^n : ℕ).bits C.1
  let F := phaseBitFinish w b (M-1).bits S
  let cost := F.gates+E.2+C.2+6*k
  have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
  have hvz : v Z = false := (phase_fresh_block_lift_value q u _).trans huz
  have hvo : v O = true := (phase_fresh_block_lift_value q u _).trans huo
  have hed : phaseReadWires v edge = (M-1).bits := phase_constant_wires_read _ Z O v hvz hvo
  obtain ⟨hp, hA, hB, hC⟩ := phase_fresh_rational_registers_spec n ys z one x hz hone
  change p.size = N+6*k+fuel*(14*k^2+18*k)+C.2 at hp
  change phaseReadWires u p.outputs.measured = b at hB
  have hE : E.2 = fuel*(14*k^2+18*k) :=
    phase_fixed_grid_digits_work n (phaseReadWires x ys) hY (by simpa only [phaseReadWires, List.length_map] using hy)
  have hlim : phaseReadWires u B = (2^n : ℕ).bits := phase_constant_wires_read _ _ _ u huz huo
  obtain ⟨hq, hscan⟩ := phase_fresh_candidate_scan_spec w p.outputs.measured p.outputs.gridSize B
    (p.lift z) (p.lift one) p.outputs.candidates u huz huo
  rw [hA, hB, hC, hlim] at hq hscan
  change q.size = p.size+S.gates at hq
  change phaseReadScan v q.outputs S.gates = S at hscan
  have hy' : phaseReadWires v (p.outputs.measured.map q.lift) = b := (phase_fresh_read_lift q u _).trans hB
  obtain ⟨ht, hfinish⟩ := phase_fresh_scan_finish_spec w (p.outputs.measured.map q.lift) edge q.outputs
    Z O v S.gates hvz hvo
  rw [hy', hed, hscan] at ht hfinish
  change t.size+S.gates = q.size+F.gates at ht
  change phaseReadScan (t.program.run v) t.outputs F.gates = F at hfinish
  constructor
  · change t.size = N+cost
    dsimp only [cost]
    omega
  · change phaseReadScan ((p.program.then (q.program.then t.program)).run x) t.outputs cost =
      { F with gates := cost }
    rw [phase_fresh_then_run, phase_fresh_then_run]
    exact congrArg (fun s : PhaseScan => { s with gates := cost }) hfinish

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
