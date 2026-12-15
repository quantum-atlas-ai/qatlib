/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMux
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshSubtract
public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Division

@[expose] public section

/-!
# Addressed signs and absolute differences

[Kitaev1995], Lemma 10. A strict comparison sets the sign of the
difference. It also orders the operands by two bitwise multiplexers, so
one fixed-width subtraction gives the absolute value.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The sign bit and little-endian magnitude word of an addressed integer. -/
structure PhaseSignedAddresses (n : ℕ) where
  negative : Fin n
  magnitude : List (Fin n)

/-- A strict comparator and two muxes order the initial unsigned operands.
Subtracting the smaller from the larger uses the ordinary nonnegative
subtractor semantics. -/
def phaseFreshAbsDiff {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one : Fin n) :
    PhaseFreshBlock n PhaseSignedAddresses :=
  let c := phaseFreshCompare k xs ys z z
  let a := xs.map c.lift
  let b := ys.map c.lift
  let hi := phaseFreshMux k b a (c.lift z) c.outputs
  let lo := phaseFreshMux k (a.map hi.lift) (b.map hi.lift) (hi.lift (c.lift z)) (hi.lift c.outputs)
  let sub := phaseFreshSubtract k (hi.outputs.map lo.lift) lo.outputs
    (lo.lift (hi.lift (c.lift z))) (lo.lift (hi.lift (c.lift one)))
  ⟨sub.size, c.program.then (hi.program.then (lo.program.then sub.program)),
    ⟨sub.lift (lo.lift (hi.lift c.outputs)), sub.outputs.1⟩⟩

/-- The first address reads the exact negativity bit, and the remaining
addresses give a fixed-width encoding of the absolute difference. There
are five, six, and six new wires per column for comparison, selection,
and subtraction respectively. -/
theorem phase_fresh_abs_diff_spec {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one : Fin n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let p := phaseFreshAbsDiff k xs ys z one
    let v := p.program.run x
    let D : ℤ := (binomialBitValue (phaseReadWires x xs) : ℤ) - binomialBitValue (phaseReadWires x ys)
    p.size = n+17*k ∧ p.outputs.magnitude.length = k ∧
      v p.outputs.negative = decide (D < 0) ∧
      binomialBitValue (phaseReadWires v p.outputs.magnitude) = D.natAbs := by
  let c := phaseFreshCompare k xs ys z z
  let a := xs.map c.lift
  let b := ys.map c.lift
  let hi := phaseFreshMux k b a (c.lift z) c.outputs
  let lo := phaseFreshMux k (a.map hi.lift) (b.map hi.lift) (hi.lift (c.lift z)) (hi.lift c.outputs)
  let z' := lo.lift (hi.lift (c.lift z))
  let one' := lo.lift (hi.lift (c.lift one))
  let sub := phaseFreshSubtract k (hi.outputs.map lo.lift) lo.outputs z' one'
  let u := c.program.run x
  let v := hi.program.run u
  let t := lo.program.run v
  let w := sub.program.run t
  let X := phaseReadWires x xs
  let Y := phaseReadWires x ys
  let A := binomialBitValue X
  let B := binomialBitValue Y
  let D : ℤ := (A : ℤ)-B
  let neg := u c.outputs
  have hX : X.length ≤ k := by simpa only [X, phaseReadWires, List.length_map] using hx
  have hY : Y.length ≤ k := by simpa only [Y, phaseReadWires, List.length_map] using hy
  have huz : u (c.lift z) = false := (phase_fresh_block_lift_value c x z).trans hz
  have hvz : v (hi.lift (c.lift z)) = false := (phase_fresh_block_lift_value hi u _).trans huz
  have htz : t z' = false := (phase_fresh_block_lift_value lo v _).trans hvz
  have huone : u (c.lift one) = true := (phase_fresh_block_lift_value c x one).trans hone
  have hvone : v (hi.lift (c.lift one)) = true := (phase_fresh_block_lift_value hi u _).trans huone
  have htone : t one' = true := (phase_fresh_block_lift_value lo v _).trans hvone
  obtain ⟨hc, hneg⟩ := phase_fresh_compare_spec k xs ys z z x hz
  change c.size = n+5*k at hc
  change neg = (binomialBitCompare k X Y (x z)).1 at hneg
  rw [hz] at hneg
  have hn : neg = true ↔ A < B := by
    rw [hneg]
    simpa only [Bool.toNat_false, add_zero, Nat.succ_le_iff] using (binomial_bit_compare k X Y false hX hY).1
  have hna : neg = decide (D < 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hn]
    change A < B ↔ (A : ℤ)-B < 0
    exact_mod_cast (show (A : ℤ) < B ↔ (A : ℤ)-B < 0 by omega)
  have hA : phaseReadWires u a = X := phase_fresh_read_lift c x xs
  have hB : phaseReadWires u b = Y := phase_fresh_read_lift c x ys
  obtain ⟨hp, hhi⟩ := phase_fresh_mux_spec k b a (c.lift z) c.outputs u huz
  change hi.size = c.size+3*k at hp
  change phaseReadWires v hi.outputs = phaseBitMux neg k (phaseReadWires u b) (phaseReadWires u a) at hhi
  rw [hA, hB] at hhi
  obtain ⟨hq, hlo⟩ := phase_fresh_mux_spec k (a.map hi.lift) (b.map hi.lift)
    (hi.lift (c.lift z)) (hi.lift c.outputs) v hvz
  change lo.size = hi.size+3*k at hq
  change phaseReadWires t lo.outputs =
    phaseBitMux (v (hi.lift c.outputs)) k (phaseReadWires v (a.map hi.lift))
      (phaseReadWires v (b.map hi.lift)) at hlo
  have hvA : phaseReadWires v (a.map hi.lift) = X := (phase_fresh_read_lift hi u a).trans hA
  have hvB : phaseReadWires v (b.map hi.lift) = Y := (phase_fresh_read_lift hi u b).trans hB
  have hvn : v (hi.lift c.outputs) = neg := phase_fresh_block_lift_value hi u _
  rw [hvA, hvB, hvn] at hlo
  let H := phaseReadWires t (hi.outputs.map lo.lift)
  let L := phaseReadWires t lo.outputs
  have hH : H = phaseBitMux neg k Y X := (phase_fresh_read_lift lo v hi.outputs).trans hhi
  have hL : L = phaseBitMux neg k X Y := hlo
  have hHlen : H.length = k := hH ▸ phase_bit_mux_length neg k Y X
  have hLlen : L.length = k := hL ▸ phase_bit_mux_length neg k X Y
  have hHval : binomialBitValue H = if neg then B else A := by
    rw [hH]
    exact phase_bit_mux_value neg k Y X hY hX
  have hLval : binomialBitValue L = if neg then A else B := by
    rw [hL]
    exact phase_bit_mux_value neg k X Y hX hY
  have hordered : binomialBitValue L ≤ binomialBitValue H := by
    rw [hHval, hLval]
    by_cases h : neg = true
    · simp [h, (hn.mp h).le]
    · have hab : B ≤ A := le_of_not_gt (mt hn.mpr h)
      simp [h, hab]
  obtain ⟨hs, hsub⟩ := phase_fresh_subtract_spec k (hi.outputs.map lo.lift) lo.outputs z' one' t htz
  change sub.size = lo.size+6*k at hs
  change (phaseReadWires w sub.outputs.1, w sub.outputs.2) = (binomialBitSubtract k H L (t one')).1 at hsub
  rw [htone] at hsub
  have hsword : phaseReadWires w sub.outputs.1 = (binomialBitSubtract k H L true).1.1 :=
    congrArg Prod.fst hsub
  obtain ⟨hval, _, hwide, _⟩ := binomial_bit_subtract k H L hHlen.le hLlen.le hordered
  have hwidth : sub.outputs.1.length = k := by
    have h := congrArg List.length hsword
    rw [show (phaseReadWires w sub.outputs.1).length = sub.outputs.1.length from List.length_map .., hwide] at h
    exact h
  have habs : binomialBitValue H-binomialBitValue L = D.natAbs := by
    rw [hHval, hLval]
    by_cases h : neg = true
    · have hAB : A ≤ B := (hn.mp h).le
      rw [ite_eq_left h, ite_eq_left h]
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_sub hAB, ← Int.natAbs_neg D, Int.natAbs_of_nonneg]
      · change (B : ℤ)-A = -((A : ℤ)-B)
        omega
      · change 0 ≤ -((A : ℤ)-B)
        omega
    · have hBA : B ≤ A := le_of_not_gt (mt hn.mpr h)
      rw [ite_eq_right h, ite_eq_right h]
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_sub hBA, Int.natAbs_of_nonneg]
      change 0 ≤ (A : ℤ)-B
      omega
  refine ⟨?_, hwidth, ?_, ?_⟩
  · change sub.size = n+17*k
    omega
  · change (c.program.then (hi.program.then (lo.program.then sub.program))).run x
      (sub.lift (lo.lift (hi.lift c.outputs))) = _
    rw [phase_fresh_then_run, phase_fresh_then_run, phase_fresh_then_run]
    exact (phase_fresh_block_lift_value sub t _).trans
      ((phase_fresh_block_lift_value lo v _).trans (hvn.trans hna))
  · change binomialBitValue
      (phaseReadWires ((c.program.then (hi.program.then (lo.program.then sub.program))).run x) sub.outputs.1) = _
    rw [phase_fresh_then_run, phase_fresh_then_run, phase_fresh_then_run]
    change binomialBitValue (phaseReadWires w sub.outputs.1) = D.natAbs
    rw [hsword, hval, habs]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
