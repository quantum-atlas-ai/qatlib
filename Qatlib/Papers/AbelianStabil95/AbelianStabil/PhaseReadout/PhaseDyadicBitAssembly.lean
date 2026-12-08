/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseDyadicCanonical
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseDyadicFlagWord
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Boolean assembly of the measured dyadic grid register

[Kitaev1995], Lemma 10. The normalized lift from one scale to the next
retains all old numerator wires, generates one new high bit, and updates
the lower-nonzero flag without resampling the low wires.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The three wires containing a three-bit octant value. -/
def phaseOctantControls (s : Fin 8) : Bool × Bool × Bool :=
  (s.val.testBit 0, s.val.testBit 1, s.val.testBit 2)

/-- The three octant wires have the expected little-endian value. -/
private theorem phase_octant_controls_value (s : Fin 8) :
    let b := phaseOctantControls s
    (s.val : ℤ) = (b.1.toNat : ℤ)+2*(b.2.1.toNat : ℤ)+4*(b.2.2.toNat : ℤ) := by
  fin_cases s <;> decide

/-- Bits of the assembled grid numerator and the three summary wires
needed by the next lift. -/
structure PhaseDyadicWires where
  bits : List Bool
  leadingLow : Bool
  leadingHigh : Bool
  lowerNonzero : Bool
  gates : ℕ

/-- Iterates the two borrow stages and a flag update, keeping all the old
numerator wires and appending one high bit at each scale. -/
def phaseDyadicBitAssembly : (n : ℕ) → (Fin (n+1) → Fin 8) → PhaseDyadicWires
  | 0, s =>
    let b := phaseOctantControls (s 0)
    ⟨[b.1, b.2.1, b.2.2], b.2.1, b.2.2, b.1, 0⟩
  | n+1, s =>
    let t := phaseDyadicBitAssembly n (fun j => s j.succ)
    let b := phaseOctantControls (s 0)
    let h := phaseDyadicHighBit b.1 b.2.1 b.2.2 t.leadingLow t.leadingHigh t.lowerNonzero
    ⟨t.bits ++ [h], t.leadingHigh, h, t.leadingLow || t.lowerNonzero,
      t.gates + phaseDyadicHighProgram.length + phaseDyadicFlagProgram.length⟩

/-- Appending a bit at the high end contributes its value times the
old word's range. -/
private theorem phase_dyadic_bit_value_append (xs : List Bool) (b : Bool) :
    binomialBitValue (xs ++ [b]) = binomialBitValue xs+2^xs.length*b.toNat := by
  induction xs with
  | nil => simp [binomialBitValue]
  | cons a xs ih =>
    simp only [List.cons_append, binomialBitValue, ih, List.length_cons, pow_succ]
    ring

/-- The Boolean register is exactly the canonical dyadic estimate, and
its summary wires describe the two high bits and the low block.
The work count charges eleven borrow instructions and one flag
instruction at every lift. -/
theorem phase_dyadic_bit_assembly_spec (n : ℕ) (s : Fin (n+1) → Fin 8) :
    let w := phaseDyadicBitAssembly n s
    let y := dyadicCanonicalNumerator n s
    let H := 2*(2 : ℤ)^n
    (binomialBitValue w.bits : ℤ) = y ∧ w.bits.length = n+3 ∧
      y/H = (w.leadingLow.toNat : ℤ)+2*(w.leadingHigh.toNat : ℤ) ∧
      decide (y%H ≠ 0) = w.lowerNonzero ∧ w.gates = 12*n := by
  induction n with
  | zero =>
    simp only [phaseDyadicBitAssembly, dyadicCanonicalNumerator, pow_zero, mul_one]
    generalize s 0 = a
    fin_cases a <;> decide
  | succ n ih =>
    let t := phaseDyadicBitAssembly n (fun j => s j.succ)
    let y := dyadicCanonicalNumerator n (fun j => s j.succ)
    let H := 2*(2 : ℤ)^n
    let b := phaseOctantControls (s 0)
    let h := phaseDyadicHighBit b.1 b.2.1 b.2.2 t.leadingLow t.leadingHigh t.lowerNonzero
    obtain ⟨hv, hl, hlead, hlow, hg⟩ := ih (fun j => s j.succ)
    have hzero : (if y%H=0 then 0 else 1 : ℤ) = (t.lowerNonzero.toNat : ℤ) := by
      have ht : ((decide (y%H ≠ 0)).toNat : ℤ) = (if y%H=0 then 0 else 1 : ℤ) := by
        by_cases hz : y%H=0 <;> simp [hz]
      rw [show decide (y%H≠0) = t.lowerNonzero from hlow] at ht
      exact ht.symm
    have hnext : phaseCanonicalDyadicLift n (s 0) y = y+(4*H)*(h.toNat : ℤ) :=
      phase_canonical_dyadic_lift_high_bit n (s 0) y _ _ _ _ _ _
        (phase_octant_controls_value (s 0)) hlead hzero
    have hH : 0 < H := by dsimp [H]; positivity
    have hscale : 2*(2 : ℤ)^(n+1) = 2*H := by rw [pow_succ]; dsimp [H]; ring
    have hp : ((2^t.bits.length : ℕ) : ℤ) = 4*H := by
      rw [show t.bits.length = n+3 from hl, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      dsimp [H]
      ring
    have ha := phase_dyadic_append_summary H y hH t.leadingLow t.leadingHigh h hlead
    change (binomialBitValue (t.bits++[h]) : ℤ) = phaseCanonicalDyadicLift n (s 0) y ∧
      (t.bits++[h]).length = n+1+3 ∧
      phaseCanonicalDyadicLift n (s 0) y/(2*(2 : ℤ)^(n+1)) =
        (t.leadingHigh.toNat : ℤ)+2*(h.toNat : ℤ) ∧
      decide (phaseCanonicalDyadicLift n (s 0) y%(2*(2 : ℤ)^(n+1)) ≠ 0) =
        (t.leadingLow || t.lowerNonzero) ∧
      t.gates+phaseDyadicHighProgram.length+phaseDyadicFlagProgram.length = 12*(n+1)
    rw [hnext, hscale]
    refine ⟨?_, ?_, ha.1, ?_, ?_⟩
    · rw [phase_dyadic_bit_value_append, Nat.cast_add, Nat.cast_mul,
        show (binomialBitValue t.bits : ℤ) = y from hv, hp]
    · rw [List.length_append, show t.bits.length = n+3 from hl]
      simp only [List.length_singleton]
    · rw [← show decide (y%H≠0) = t.lowerNonzero from hlow]
      exact ha.2
    · rw [show t.gates = 12*n from hg]
      have h₁ : phaseDyadicHighProgram.length = 11 := by decide
      have h₂ : phaseDyadicFlagProgram.length = 1 := by decide
      rw [h₁, h₂]
      omega

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
