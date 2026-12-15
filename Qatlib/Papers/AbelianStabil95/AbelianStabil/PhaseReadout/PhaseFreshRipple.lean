/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshCells
public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Comparison

@[expose] public section

/-!
# Addressed ripple arithmetic for integer phase tests

Each fixed-width ripple step allocates the five actual Boolean assignments
of its cell. A supplied false wire pads shorter words, and the resulting
list of addresses compiles to the source quantum basis.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Reads a head bit through a specified false padding wire. -/
theorem phase_read_wires_head {n : ℕ} (x : Reg n) (xs : List (Fin n)) (z : Fin n)
    (hz : x z = false) : x (xs.headD z) = (phaseReadWires x xs).headD false := by
  cases xs <;> simp [phaseReadWires, hz]

/-- Reading the tail of a lifted word keeps the original tail values. -/
theorem phase_read_wires_lift_tail {n : ℕ} {A : ℕ → Type} (p : PhaseFreshBlock n A)
    (x : Reg n) (xs : List (Fin n)) :
    phaseReadWires (p.program.run x) (xs.tail.map p.lift) = (phaseReadWires x xs).tail := by
  rw [phase_fresh_read_lift]
  cases xs <;> rfl

/-- Allocates the addressed ripple adder with a given carry and padding
wire. The returned word includes the final carry bit. -/
def phaseFreshAdd : (k : ℕ) → {n : ℕ} → List (Fin n) → List (Fin n) → Fin n → Fin n →
    PhaseFreshBlock n (fun m => List (Fin m))
  | 0, n, _, _, _, c => ⟨n, .empty n, [c]⟩
  | k+1, _, xs, ys, z, c =>
    let p := phaseFreshAdderCell (xs.headD z) (ys.headD z) c
    let t := phaseFreshAdd k (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs.2
    ⟨t.size, p.program.then t.program, t.lift p.outputs.1 :: t.outputs⟩

/-- The adder uses five fresh wires per column and its output word agrees
with the existing counted ripple adder. -/
theorem phase_fresh_add_spec (k : ℕ) {n : ℕ} (xs ys : List (Fin n)) (z c : Fin n)
    (x : Reg n) (hz : x z = false) :
    let q := phaseFreshAdd k xs ys z c
    q.size = n+5*k ∧
      phaseReadWires (q.program.run x) q.outputs =
        (binomialBitAdd k (phaseReadWires x xs) (phaseReadWires x ys) (x c)).1 := by
  induction k generalizing n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    let p := phaseFreshAdderCell (xs.headD z) (ys.headD z) c
    let u := p.program.run x
    let t := phaseFreshAdd k (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs.2
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    have H := ih (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs.2 u huz
    obtain ⟨ht, hv⟩ := H
    change t.size = p.size+5*k at ht
    have hc := phase_fresh_adder_cell_eval (xs.headD z) (ys.headD z) c x
    let f := binomialFullAdder ((phaseReadWires x xs).headD false)
      ((phaseReadWires x ys).headD false) (x c)
    have he : (u p.outputs.1, u p.outputs.2) = f := by
      change (u p.outputs.1, u p.outputs.2) = _ at hc
      rw [phase_read_wires_head x xs z hz, phase_read_wires_head x ys z hz] at hc
      exact hc
    change phaseReadWires (t.program.run u) t.outputs = _ at hv
    rw [phase_read_wires_lift_tail p x xs, phase_read_wires_lift_tail p x ys,
      show u p.outputs.2 = f.2 from congrArg Prod.snd he] at hv
    constructor
    · change t.size = n+5*(k+1)
      rw [ht]
      change n+5+5*k = n+5*(k+1)
      omega
    · change phaseReadWires ((p.program.then t.program).run x) (t.lift p.outputs.1 :: t.outputs) = _
      rw [phase_fresh_then_run]
      change t.program.run u (t.lift p.outputs.1) :: phaseReadWires (t.program.run u) t.outputs = _
      rw [phase_fresh_block_lift_value t u p.outputs.1, show u p.outputs.1 = f.1 from congrArg Prod.fst he, hv]
      rfl

/-- Allocates the addressed comparison carry chain. The incoming bit
selects strict or non-strict comparison. -/
def phaseFreshCompare : (k : ℕ) → {n : ℕ} → List (Fin n) → List (Fin n) → Fin n → Fin n →
    PhaseFreshBlock n Fin
  | 0, n, _, _, _, c => ⟨n, .empty n, c⟩
  | k+1, _, xs, ys, z, c =>
    let p := phaseFreshCompareCell (xs.headD z) (ys.headD z) c
    let t := phaseFreshCompare k (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs
    ⟨t.size, p.program.then t.program, t.outputs⟩

/-- The comparison uses five fresh wires per column and agrees with the
locked Boolean semantics. -/
theorem phase_fresh_compare_spec (k : ℕ) {n : ℕ} (xs ys : List (Fin n)) (z c : Fin n)
    (x : Reg n) (hz : x z = false) :
    let q := phaseFreshCompare k xs ys z c
    q.size = n+5*k ∧
      q.program.run x q.outputs =
        (binomialBitCompare k (phaseReadWires x xs) (phaseReadWires x ys) (x c)).1 := by
  induction k generalizing n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    let p := phaseFreshCompareCell (xs.headD z) (ys.headD z) c
    let u := p.program.run x
    let t := phaseFreshCompare k (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    obtain ⟨ht, hv⟩ := ih (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs u huz
    change t.size = p.size+5*k at ht
    have hc := phase_fresh_compare_cell_eval (xs.headD z) (ys.headD z) c x
    change u p.outputs = _ at hc
    rw [phase_read_wires_head x xs z hz, phase_read_wires_head x ys z hz] at hc
    change t.program.run u t.outputs = _ at hv
    rw [phase_read_wires_lift_tail p x xs, phase_read_wires_lift_tail p x ys, hc] at hv
    constructor
    · change t.size = n+5*(k+1)
      rw [ht]
      change n+5+5*k = n+5*(k+1)
      omega
    · change (p.program.then t.program).run x t.outputs = _
      rw [phase_fresh_then_run]
      exact hv

/-- The addressed result of a padded comparison is the usual unsigned
comparison when the incoming carry wire is true. -/
theorem phase_fresh_compare_le {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z c : Fin n)
    (x : Reg n) (hz : x z = false) (hc : x c = true) (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let q := phaseFreshCompare k xs ys z c
    (q.program.run x q.outputs = true) ↔
      binomialBitValue (phaseReadWires x xs) ≤ binomialBitValue (phaseReadWires x ys) := by
  have h := (phase_fresh_compare_spec k xs ys z c x hz).2
  rw [hc] at h
  have hxs : (phaseReadWires x xs).length ≤ k := by simpa only [phaseReadWires, List.length_map] using hx
  have hys : (phaseReadWires x ys).length ≤ k := by simpa only [phaseReadWires, List.length_map] using hy
  dsimp only
  rw [h]
  simpa only [Bool.toNat_true, Nat.add_le_add_iff_right] using (binomial_bit_compare k _ _ true hxs hys).1

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
