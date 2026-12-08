/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshAbsDiff
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshPopulationCount

@[expose] public section

/-!
# Addressed integer coordinates of the Hadamard sample

[Kitaev1995], Lemma 10. The two balanced populations feed addressed
signed differences. The size of the fixed sample count is encoded by
reusing two constant wires, and a shift is implemented by the zero
wire at the low address of each population word.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- A fixed bit word may reuse the two known constant addresses. -/
def phaseConstantWires {n : ℕ} (bits : List Bool) (z one : Fin n) : List (Fin n) :=
  bits.map (fun b => if b then one else z)

/-- Reusing constant addresses gives the intended fixed bit word. -/
theorem phase_constant_wires_read {n : ℕ} (bits : List Bool) (z one : Fin n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    phaseReadWires x (phaseConstantWires bits z one) = bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    change x (if b then one else z) :: phaseReadWires x (phaseConstantWires bits z one) = b :: bits
    rw [ih]
    cases b <;> simp [hz, hone]

/-- One pair of signed coordinates at the output of a Boolean program. -/
abbrev PhaseCoordinateAddresses (n : ℕ) := PhaseSignedAddresses n × PhaseSignedAddresses n

/-- Forms the cosine coordinate (s-2c) and the sine coordinate (2d-s)
in sign-magnitude representation. -/
def phaseFreshSampleCoordinates {n : ℕ} (s : ℕ) (cs ss : Fin s → Fin n) (z one : Fin n) :
    PhaseFreshBlock n PhaseCoordinateAddresses :=
  let p := phaseFreshSampleCounts s cs ss z
  let k := s.size+2
  let Z := p.lift z
  let O := p.lift one
  let C := phaseConstantWires s.bits Z O
  let q := phaseFreshAbsDiff k C (Z :: p.outputs.1) Z O
  let r := phaseFreshAbsDiff k ((Z :: p.outputs.2).map q.lift) (C.map q.lift) (q.lift Z) (q.lift O)
  ⟨r.size, p.program.then (q.program.then r.program),
    (⟨r.lift q.outputs.negative, q.outputs.magnitude.map r.lift⟩, r.outputs)⟩

set_option maxHeartbeats 500000 in
/-- The two sign and magnitude outputs are exactly the original empirical
integer coordinates, and their joint workspace is linear in the sample
count with a further term for the two signed differences. -/
theorem phase_fresh_sample_coordinates_spec {n s : ℕ}
    (cs ss : Fin s → Fin n) (z one : Fin n) (x : Reg n) (ω : Fin (s+s) → Bool)
    (hz : x z = false) (hone : x one = true)
    (hc : ∀ j, x (cs j) = ω (Fin.castAdd s j)) (hs : ∀ j, x (ss j) = ω (Fin.natAdd s j)) :
    let p := phaseFreshSampleCoordinates s cs ss z one
    let y := p.program.run x
    let c := phaseSampleCoordinates s ω
    let k := s.size+2
    p.size ≤ n+40*s+34*k ∧
      p.outputs.1.magnitude.length = k ∧ p.outputs.2.magnitude.length = k ∧
      y p.outputs.1.negative = decide (c.1 < 0) ∧ y p.outputs.2.negative = decide (c.2 < 0) ∧
      binomialBitValue (phaseReadWires y p.outputs.1.magnitude) = c.1.natAbs ∧
      binomialBitValue (phaseReadWires y p.outputs.2.magnitude) = c.2.natAbs := by
  let p := phaseFreshSampleCounts s cs ss z
  let k := s.size+2
  let Z := p.lift z
  let O := p.lift one
  let C := phaseConstantWires s.bits Z O
  let X := Z :: p.outputs.1
  let Y := Z :: p.outputs.2
  let q := phaseFreshAbsDiff k C X Z O
  let r := phaseFreshAbsDiff k (Y.map q.lift) (C.map q.lift) (q.lift Z) (q.lift O)
  let u := p.program.run x
  let v := q.program.run u
  let w := r.program.run v
  let c := phaseSampleCoordinates s ω
  have huZ : u Z = false := (phase_fresh_block_lift_value p x z).trans hz
  have huO : u O = true := (phase_fresh_block_lift_value p x one).trans hone
  have hvZ : v (q.lift Z) = false := (phase_fresh_block_lift_value q u Z).trans huZ
  have hvO : v (q.lift O) = true := (phase_fresh_block_lift_value q u O).trans huO
  obtain ⟨_, hsize, hcount₀, hcount₁⟩ := phase_fresh_sample_counts_spec cs ss z x ω hz hc hs
  change p.size ≤ n+40*s at hsize
  change phaseReadWires u p.outputs.1 = (phaseSampleCountBits s ω).1.1 at hcount₀
  change phaseReadWires u p.outputs.2 = (phaseSampleCountBits s ω).1.2 at hcount₁
  obtain ⟨hval, hlu, hlv, _⟩ := phase_sample_count_bits_spec s ω
  have hcnt₀ : binomialBitValue (phaseReadWires u p.outputs.1) = (phaseSampleCounts s ω).1 := by
    rw [hcount₀]
    exact congrArg Prod.fst hval
  have hcnt₁ : binomialBitValue (phaseReadWires u p.outputs.2) = (phaseSampleCounts s ω).2 := by
    rw [hcount₁]
    exact congrArg Prod.snd hval
  have hC : phaseReadWires u C = s.bits := phase_constant_wires_read s.bits Z O u huZ huO
  have hX : binomialBitValue (phaseReadWires u X) = 2*(phaseSampleCounts s ω).1 := by
    change (u Z).toNat+2*binomialBitValue (phaseReadWires u p.outputs.1) = _
    rw [huZ, Bool.toNat_false, zero_add, hcnt₀]
  have hY : binomialBitValue (phaseReadWires u Y) = 2*(phaseSampleCounts s ω).2 := by
    change (u Z).toNat+2*binomialBitValue (phaseReadWires u p.outputs.2) = _
    rw [huZ, Bool.toNat_false, zero_add, hcnt₁]
  have hCw : C.length ≤ k := by
    simp only [C, phaseConstantWires, List.length_map, ← Nat.size_eq_bits_len, k]
    omega
  have hXw : X.length ≤ k := by
    change p.outputs.1.length+1 ≤ k
    rw [← show (phaseReadWires u p.outputs.1).length = p.outputs.1.length from List.length_map .., hcount₀, hlu]
  have hYw : Y.length ≤ k := by
    change p.outputs.2.length+1 ≤ k
    rw [← show (phaseReadWires u p.outputs.2).length = p.outputs.2.length from List.length_map .., hcount₁, hlv]
  have hcos : (binomialBitValue (phaseReadWires u C) : ℤ)-binomialBitValue (phaseReadWires u X) = c.1 := by
    rw [hC, binomial_bit_value_bits, hX]
    simp only [c, phaseSampleCoordinates, Nat.cast_mul, Nat.cast_ofNat]
  have hsin : (binomialBitValue (phaseReadWires v (Y.map q.lift)) : ℤ)-
      binomialBitValue (phaseReadWires v (C.map q.lift)) = c.2 := by
    have ha : phaseReadWires v (Y.map q.lift) = phaseReadWires u Y := phase_fresh_read_lift q u Y
    have hb : phaseReadWires v (C.map q.lift) = phaseReadWires u C := phase_fresh_read_lift q u C
    rw [ha, hb, hC, binomial_bit_value_bits, hY]
    simp only [c, phaseSampleCoordinates, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨hq, hqw, hqneg, hqabs⟩ := phase_fresh_abs_diff_spec k C X Z O u huZ huO hCw hXw
  obtain ⟨hr, hrw, hrneg, hrabs⟩ := phase_fresh_abs_diff_spec k (Y.map q.lift) (C.map q.lift)
    (q.lift Z) (q.lift O) v hvZ hvO (by simpa only [List.length_map] using hYw)
    (by simpa only [List.length_map] using hCw)
  rw [hcos] at hqneg hqabs
  rw [hsin] at hrneg hrabs
  change binomialBitValue (phaseReadWires v q.outputs.magnitude) = c.1.natAbs at hqabs
  change binomialBitValue (phaseReadWires w r.outputs.magnitude) = c.2.natAbs at hrabs
  change q.size = p.size+17*k at hq
  change r.size = q.size+17*k at hr
  have hrun : (p.program.then (q.program.then r.program)).run x = w := by
    rw [phase_fresh_then_run, phase_fresh_then_run]
  refine ⟨?_, ?_, hrw, ?_, ?_, ?_, ?_⟩
  · change r.size ≤ _
    omega
  · change (q.outputs.magnitude.map r.lift).length = _
    rw [List.length_map]
    exact hqw
  · change (p.program.then (q.program.then r.program)).run x (r.lift q.outputs.negative) = _
    rw [hrun]
    exact (phase_fresh_block_lift_value r v _).trans hqneg
  · change (p.program.then (q.program.then r.program)).run x r.outputs.negative = _
    rw [hrun]
    exact hrneg
  · change binomialBitValue
      (phaseReadWires ((p.program.then (q.program.then r.program)).run x) (q.outputs.magnitude.map r.lift)) = _
    rw [hrun]
    exact (congrArg binomialBitValue (phase_fresh_read_lift r v q.outputs.magnitude)).trans hqabs
  · change binomialBitValue (phaseReadWires ((p.program.then (q.program.then r.program)).run x) r.outputs.magnitude) = _
    rw [hrun]
    exact hrabs

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
