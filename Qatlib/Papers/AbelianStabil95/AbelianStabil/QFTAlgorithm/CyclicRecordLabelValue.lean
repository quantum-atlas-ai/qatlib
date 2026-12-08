/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicRecordLabelCircuit
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicRecordPhaseRange
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicReadoutCopyBound
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Values produced by the physical cyclic label decoder

[Kitaev1995], Section 5, Equation (23). The native binary XOR
decoder computes the same label as the total rational readout
on every raw record. A successful exact eigenphase therefore
computes its corresponding Fourier label.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- A disabled output mux reads as the all-zero natural value. -/
private theorem cyclic_disabled_label (w : ℕ) (xs : List Bool) :
    binomialBitValue (phaseBitMux false w xs []) = 0 := by
  induction w generalizing xs with
  | zero => rfl
  | succ w ih => simp [phaseBitMux, binomialBitValue, ih]

/-- The physical binary decoder's output encodes exactly the
logical label for every raw record, with zero on a failed scan. -/
theorem cyclic_record_label_value {q : ℕ} [NeZero q] (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) :
    (binomialBitValue (cyclicRecordLabelBits q n s ω) : ZMod q) =
      cyclicLabelWithDefault q n s ω := by
  let r := phaseIntegerPermutationResult n s ω
  let w := cyclicRecordLabelWidth q n
  unfold cyclicLabelWithDefault cyclicLabelFromRecord
  rw [phase_source_physical_result_eq n s ω hn hs]
  cases hf : r.found
  · change (binomialBitValue (cyclicFixedLabelBits w q.bits r).1 : ZMod q) = (r.read.map (cyclicLabelOfPhase q)).getD 0
    simp only [cyclicFixedLabelBits, hf, cyclic_disabled_label, PhaseScan.read,
      Bool.false_eq_true, ite_false, Option.map_none, Option.getD_none, Nat.cast_zero]
  · have hp := cyclic_record_phase_proper n s ω hf
    change binomialBitValue r.numerator < binomialBitValue r.denominator at hp
    let P := binomialBitValue r.numerator
    let D := binomialBitValue r.denominator
    have hW : 1+r.numerator.length+r.denominator.length = 1+2*phaseRationalWordWidth n := by
      have he := phase_fixed_decoder_result_width n (phaseIntegerGridBits n s ω)
      change (phaseScanBits r).length = _ at he
      simp only [phaseScanBits,List.length_cons,List.length_append] at he
      omega
    have hNw : r.numerator.length ≤ w := (show r.numerator.length ≤ 1+2*phaseRationalWordWidth n
      by omega).trans (Nat.le_max_right _ _)
    have hDw : r.denominator.length ≤ w := (show r.denominator.length ≤ 1+2*phaseRationalWordWidth n
      by omega).trans (Nat.le_max_right _ _)
    have hq0 := Nat.pos_of_ne_zero (NeZero.ne q)
    have hd : 0 < D := Nat.zero_lt_of_lt hp
    have hv := (cyclic_fixed_label_bits_spec w q.bits r (Nat.le_max_left _ _) hNw hDw
      (by simpa only [binomial_bit_value_bits] using hq0) hd hp hf).1
    change binomialBitValue (cyclicFixedLabelBits w q.bits r).1 =
      (binomialBitValue q.bits-binomialBitValue q.bits*P/D)%binomialBitValue q.bits at hv
    rw [binomial_bit_value_bits] at hv
    have hquot : q*P/D < q := (Nat.div_lt_iff_lt_mul hd).mpr
      (Nat.mul_lt_mul_of_pos_left hp hq0)
    have hfloor : ⌊(q : ℚ)*((P : ℚ)/D)⌋ = (q*P/D : ℕ) := by
      rw [← mul_div_assoc, ← Nat.cast_mul, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]
    change (binomialBitValue (cyclicFixedLabelBits w q.bits r).1 : ZMod q) = (r.read.map (cyclicLabelOfPhase q)).getD 0
    rw [hv]
    simp only [PhaseScan.read, hf, ite_true, Option.map_some, Option.getD_some, cyclicLabelOfPhase]
    change (((q-q*P/D)%q : ℕ) : ZMod q) = -(⌊(q : ℚ)*((P : ℚ)/D)⌋ : ZMod q)
    rw [hfloor, ZMod.natCast_mod, Nat.cast_sub hquot.le, ZMod.natCast_self, zero_sub, Int.cast_natCast]

/-- The decoder's natural output already lies in the cyclic range
before viewing it as a residue. -/
theorem cyclic_record_label_lt {q : ℕ} [NeZero q] (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    binomialBitValue (cyclicRecordLabelBits q n s ω) < q := by
  let r := phaseIntegerPermutationResult n s ω
  let w := cyclicRecordLabelWidth q n
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hW : 1+r.numerator.length+r.denominator.length = 1+2*phaseRationalWordWidth n := by
    have he := phase_fixed_decoder_result_width n (phaseIntegerGridBits n s ω)
    change (phaseScanBits r).length = _ at he
    simp only [phaseScanBits,List.length_cons,List.length_append] at he
    omega
  have hNw : r.numerator.length ≤ w := (show r.numerator.length ≤ 1+2*phaseRationalWordWidth n
    by omega).trans (Nat.le_max_right _ _)
  have hDw : r.denominator.length ≤ w := (show r.denominator.length ≤ 1+2*phaseRationalWordWidth n
    by omega).trans (Nat.le_max_right _ _)
  change binomialBitValue (cyclicFixedLabelBits w q.bits r).1 < q
  cases hf : r.found
  · simpa only [cyclicFixedLabelBits,hf,cyclic_disabled_label] using hq
  · have hp := cyclic_record_phase_proper n s ω hf
    have hd : 0 < binomialBitValue r.denominator := Nat.zero_lt_of_lt hp
    have hv := (cyclic_fixed_label_bits_spec w q.bits r (Nat.le_max_left _ _) hNw hDw
      (by simpa only [binomial_bit_value_bits] using hq) hd hp hf).1
    rw [hv, binomial_bit_value_bits]
    exact Nat.mod_lt _ hq

/-- On a record reporting the exact eigenphase, the physical decoder
returns the original positive Fourier label. -/
theorem cyclic_record_label_hits {q : ℕ} [NeZero q] (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) (a : ZMod q)
    (h : phaseSourcePhysicalResult n s ω = some (cyclicCanonicalPhase a)) :
    (binomialBitValue (cyclicRecordLabelBits q n s ω) : ZMod q) = a := by
  rw [cyclic_record_label_value n s ω hn hs, cyclicLabelWithDefault, cyclicLabelFromRecord,
    h, Option.map_some, Option.getD_some, cyclic_label_of_canonical_phase]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
