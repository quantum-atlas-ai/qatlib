/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMeasuredGrid
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshFixedDecoder
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseIntegerPermutationReadout

@[expose] public section

/-!
# Actual Q postprocessing from the multiscale record to the exact phase

[Kitaev1995], Theorem 1. The addressed dyadic numerator enters the fixed
rational decoder directly. A single compute–copy–uncompute sequence
returns the found bit and both rational registers to a clean output bank.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- One width for each of the two rational output words. -/
def phaseRationalWordWidth (n : ℕ) : ℕ := (2*n+2)*(4*n+2+1)

/-- The fixed decoder's explicit polynomial bound on assigned wires. -/
def phaseFixedDecoderWorkBound (n : ℕ) : ℕ :=
  let k := 2*n+2
  let f := 4*n+2
  let w := phaseRationalWordWidth n
  f*(14*k^2+18*k)+(f+1)*f*(11*w^2+15*w)+6*w*(f+1)+(f+1)*(22*w^2+81*w+15)+16*w+2+6*k

/-- The canonical order of the Boolean output bank. -/
def phaseScanBits (s : PhaseScan) : List Bool := s.found :: (s.numerator ++ s.denominator)

/-- Physical addresses in the same order as the Boolean output bank. -/
def PhaseScanAddresses.bank {n : ℕ} (s : PhaseScanAddresses n) : List (Fin n) :=
  s.found :: (s.numerator ++ s.denominator)

/-- The bank view forgets the work ledger but preserves all output bits. -/
theorem phase_read_scan_bank {n : ℕ} (x : Reg n) (p : PhaseScanAddresses n) (spent : ℕ) :
    phaseReadWires x p.bank = phaseScanBits (phaseReadScan x p spent) := by
  simp [phaseReadWires, PhaseScanAddresses.bank, phaseScanBits, phaseReadScan]

/-- Both output registers of the fixed decoder are padded to its shared
rational width, including the zero-phase endpoint. -/
theorem phase_fixed_decoder_result_width (n : ℕ) (ys : List Bool) :
    (phaseScanBits (permutationPhaseFixedBoolean n ys)).length = 1+2*phaseRationalWordWidth n := by
  simp [phaseScanBits, permutationPhaseFixedBoolean, phaseBitFinish, phase_bit_mux_length,
    phaseRationalWordWidth]
  omega

/-- Wires the multiscale grid directly to the rational decoder with
one contiguous workspace. -/
def phaseFreshMeasuredDecoder {N : ℕ} (n s : ℕ)
    (cs ss : Fin ((2*n-2)+1) → Fin s → Fin N) (z one : Fin N) :
    PhaseFreshBlock N PhaseScanAddresses :=
  let p := phaseFreshMeasuredGrid s (2*n-2) cs ss z one
  let q := phaseFreshFixedDecoder n p.outputs.bits (p.lift z) (p.lift one)
  ⟨q.size, p.program.then q.program, q.outputs⟩

set_option maxHeartbeats 650000 in
/-- The complete addressed program reads the established exact
permutation result. All work is charged to the multiscale grid and
the fixed rational-decoder ledger. -/
theorem phase_fresh_measured_decoder_spec {N : ℕ} (n s : ℕ)
    (cs ss : Fin ((2*n-2)+1) → Fin s → Fin N) (z one : Fin N) (x : Reg N)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s)
    (hn : 0 < n) (hs : 0 < s) (hz : x z = false) (hone : x one = true)
    (hc : ∀ i j, x (cs i j) = ω i (Fin.castAdd s j)) (hS : ∀ i j, x (ss i j) = ω i (Fin.natAdd s j)) :
    let r := phaseFreshMeasuredDecoder n s cs ss z one
    let R := phaseIntegerPermutationResult n s ω
    r.size ≤ N+853*s*((2*n-2)+1)+12*(2*n-2)+phaseFixedDecoderWorkBound n ∧
      phaseReadScan (r.program.run x) r.outputs R.gates = R := by
  let d := 2*n-2
  let p := phaseFreshMeasuredGrid s d cs ss z one
  let u := p.program.run x
  let q := phaseFreshFixedDecoder n p.outputs.bits (p.lift z) (p.lift one)
  let R := phaseIntegerPermutationResult n s ω
  let Y := phaseIntegerGridBits n s ω
  obtain ⟨hp, hb, _, _, _⟩ := phase_fresh_measured_grid_spec d cs ss z one x ω hz hone hs hc hS
  change p.size ≤ N+853*s*(d+1)+12*d at hp
  change phaseReadWires u p.outputs.bits = Y at hb
  obtain ⟨hY, hlen, _⟩ := phase_integer_grid_bits_spec n s hn ω
  have hv : binomialBitValue (phaseReadWires u p.outputs.bits) < permutationPhaseGridSize n := hb ▸ hY
  have hw : p.outputs.bits.length ≤ 2*n+2 := by
    have l := congrArg List.length hb
    change (p.outputs.bits.map u).length = Y.length at l
    rw [List.length_map] at l
    rw [l]
    exact hlen.trans (by omega)
  have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
  obtain ⟨hq, h⟩ := phase_fresh_fixed_decoder_spec n p.outputs.bits (p.lift z) (p.lift one) u huz huo hv hw
  rw [hb] at hq h
  change q.size = p.size+R.gates at hq
  have hR : R.gates ≤ phaseFixedDecoderWorkBound n :=
    (permutation_phase_fixed_boolean_spec n Y hY (hlen.trans (by omega))).2
  constructor
  · change q.size ≤ N+853*s*(d+1)+12*d+phaseFixedDecoderWorkBound n
    omega
  · change phaseReadScan ((p.program.then q.program).run x) q.outputs R.gates = R
    rw [phase_fresh_then_run]
    exact h

/-- A single actual Q word producing the found and rational registers,
with the input and work restored after the output copy. -/
noncomputable def phaseMeasuredDecoderCircuit {N : ℕ} (n s : ℕ)
    (cs ss : Fin ((2*n-2)+1) → Fin s → Fin N) (z one : Fin N) :
    let p := phaseFreshMeasuredDecoder n s cs ss z one
    Circuit (Reg (p.size+p.outputs.bank.length)) :=
  let p := phaseFreshMeasuredDecoder n s cs ss z one
  phaseFreshCircuit p.program p.outputs.bank.get

/-- The complete postprocessing is unitary, uses no permutation queries
and has an explicit bound in the number of trials plus a polynomial
in the source register size. -/
theorem phase_measured_decoder_circuit_resources {N : ℕ} (n s : ℕ)
    (cs ss : Fin ((2*n-2)+1) → Fin s → Fin N) (z one : Fin N) (x : Reg N)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s)
    (hn : 0 < n) (hs : 0 < s) (hz : x z = false) (hone : x one = true)
    (hc : ∀ i j, x (cs i j) = ω i (Fin.castAdd s j)) (hS : ∀ i j, x (ss i j) = ω i (Fin.natAdd s j)) :
    let p := phaseFreshMeasuredDecoder n s cs ss z one
    let q := phaseMeasuredDecoderCircuit n s cs ss z one
    IsUnitaryCircuit q ∧ QueryCount q = 0 ∧
      p.size+p.outputs.bank.length ≤ N+853*s*((2*n-2)+1)+12*(2*n-2)+phaseFixedDecoderWorkBound n+
        1+2*phaseRationalWordWidth n ∧
      GateCount q ≤ 5118*s*((2*n-2)+1)+72*(2*n-2)+6*phaseFixedDecoderWorkBound n+
        1+2*phaseRationalWordWidth n := by
  let d := 2*n-2
  let p := phaseFreshMeasuredDecoder n s cs ss z one
  let R := phaseIntegerPermutationResult n s ω
  obtain ⟨hp, hv⟩ := phase_fresh_measured_decoder_spec n s cs ss z one x ω hn hs hz hone hc hS
  change p.size ≤ N+853*s*(d+1)+12*d+phaseFixedDecoderWorkBound n at hp
  have hbytes : phaseReadWires (p.program.run x) p.outputs.bank = phaseScanBits R :=
    (phase_read_scan_bank (p.program.run x) p.outputs R.gates).trans (congrArg phaseScanBits hv)
  have hwidth : p.outputs.bank.length = 1+2*phaseRationalWordWidth n := by
    have h := congrArg List.length hbytes
    change (p.outputs.bank.map (p.program.run x)).length = _ at h
    rw [List.length_map, show (phaseScanBits R).length = 1+2*phaseRationalWordWidth n from
      phase_fixed_decoder_result_width n (phaseIntegerGridBits n s ω)] at h
    exact h
  obtain ⟨hu, hquery, hg⟩ := phase_fresh_circuit_resources p.program p.outputs.bank.get
  refine ⟨hu, hquery, ?_, ?_⟩
  · change p.size+p.outputs.bank.length ≤ N+853*s*(d+1)+12*d+phaseFixedDecoderWorkBound n+
       1+2*phaseRationalWordWidth n
    omega
  · calc
      GateCount (phaseMeasuredDecoderCircuit n s cs ss z one) ≤ 6*(p.size-N)+p.outputs.bank.length := hg
      _ ≤ 6*(853*s*(d+1)+12*d+phaseFixedDecoderWorkBound n)+(1+2*phaseRationalWordWidth n) := by omega
      _ = 5118*s*((2*n-2)+1)+72*(2*n-2)+6*phaseFixedDecoderWorkBound n+1+2*phaseRationalWordWidth n := by
        dsimp only [d]
        ring

/-- The clean output bank of the actual Q word holds precisely the
Boolean found bit and the two rational registers of the source decoder. -/
theorem phase_measured_decoder_circuit_on_ket {N : ℕ} (n s : ℕ)
    (cs ss : Fin ((2*n-2)+1) → Fin s → Fin N) (z one : Fin N)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) :
    let p := phaseFreshMeasuredDecoder n s cs ss z one
    let d := p.outputs.bank.length
    ∀ v : Reg (p.size+d),
      let x : Reg N := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size d)))
      x z = false → x one = true →
      (∀ i j, x (cs i j) = ω i (Fin.castAdd s j)) → (∀ i j, x (ss i j) = ω i (Fin.natAdd s j)) →
      (∀ j : Fin d, v (Fin.natAdd p.size j) = false) →
      (∀ i : Fin (p.size+d), N ≤ i.val → i.val < p.size → v i = false) →
      ∃ y : Reg (p.size+d),
        Run (1 : Matrix (Reg (p.size+d)) (Reg (p.size+d)) ℂ)
          (phaseMeasuredDecoderCircuit n s cs ss z one) (Ket v) = Ket y ∧
        (∀ i, i.val < p.size → y i = v i) ∧
        (List.ofFn fun j : Fin d => y (Fin.natAdd p.size j)) =
          phaseScanBits (phaseIntegerPermutationResult n s ω) := by
  intro p d v x hz hone hc hS hresult hwork
  let R := phaseIntegerPermutationResult n s ω
  obtain ⟨hrun, hkeep, hout⟩ := phase_fresh_circuit_on_ket p.program p.outputs.bank.get v hwork
  obtain ⟨_, hv⟩ := phase_fresh_measured_decoder_spec n s cs ss z one x ω hn hs hz hone hc hS
  refine ⟨_, hrun, hkeep, ?_⟩
  calc
    _ = List.ofFn (fun j : Fin d => p.program.run x (p.outputs.bank.get j)) := by
      apply congrArg List.ofFn
      funext j
      rw [hout j, hresult j, Bool.false_xor]
    _ = phaseReadWires (p.program.run x) p.outputs.bank :=
      List.ofFn_getElem_eq_map p.outputs.bank (p.program.run x)
    _ = phaseScanBits R :=
      (phase_read_scan_bank (p.program.run x) p.outputs R.gates).trans (congrArg phaseScanBits hv)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
