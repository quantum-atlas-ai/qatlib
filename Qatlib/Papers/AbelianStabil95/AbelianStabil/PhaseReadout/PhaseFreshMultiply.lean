/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshRipple
public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Arithmetic

@[expose] public section

/-!
# Addressed Boolean multiplication for the octant tests

The layout follows the counted shift, mask, and add program in the
Boolean arithmetic library. Each multiplication reserves a quadratic
number of fresh work wires, even when both operands use the same input
addresses as in the integer squares of the phase classifier.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Conjoins each word wire with the same control, allocating one fresh
wire per position. The controls always lie in the original prefix. -/
def phaseFreshMask {n : ℕ} (b : Fin n) : List (Fin n) → PhaseFreshBlock n (fun m => List (Fin m))
  | [] => ⟨n, .empty n, []⟩
  | a :: as =>
    let p := phaseFreshMask b as
    ⟨p.size+1, p.program.push (.binary .and (p.lift b) (p.lift a)),
      Fin.last p.size :: p.outputs.map Fin.castSucc⟩

/-- The word view on the old prefix survives the addition of a new wire. -/
private theorem phase_read_snoc {n : ℕ} (x : Reg n) (v : Bool) (as : List (Fin n)) :
    phaseReadWires (Fin.snoc x v) (as.map Fin.castSucc) = phaseReadWires x as := by
  unfold phaseReadWires
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact Fin.snoc_castSucc (α := fun _ => Bool) v x i

/-- The address mask has the same output as the locked bit-list mask. -/
theorem phase_fresh_mask_spec {n : ℕ} (b : Fin n) (xs : List (Fin n)) (x : Reg n) :
    let p := phaseFreshMask b xs
    p.size = n+xs.length ∧
      phaseReadWires (p.program.run x) p.outputs = (binomialBitMask (x b) (phaseReadWires x xs)).1 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    let p := phaseFreshMask b as
    let u := p.program.run x
    obtain ⟨hlen, hu⟩ := ih
    constructor
    · change p.size+1 = n+(a::as).length
      rw [show p.size = n+as.length from hlen]
      rfl
    · change phaseReadWires (Fin.snoc u (u (p.lift b) && u (p.lift a)))
        (Fin.last p.size :: p.outputs.map Fin.castSucc) = _
      change (Fin.snoc u (u (p.lift b) && u (p.lift a)) : Reg (p.size+1)) (Fin.last p.size) ::
        phaseReadWires (Fin.snoc u (u (p.lift b) && u (p.lift a))) (p.outputs.map Fin.castSucc) = _
      rw [Fin.snoc_last, phase_read_snoc]
      have hb : u (p.lift b) = x b := phase_fresh_block_lift_value p x b
      have ha : u (p.lift a) = x a := phase_fresh_block_lift_value p x a
      change phaseReadWires u p.outputs = _ at hu
      rw [hb, ha, hu]
      rfl

/-- An addressed multiplier using the same fixed ripple sizes as the
locked product. The padding wire supplies false for shifts and carries. -/
def phaseFreshMul {n : ℕ} (ys : List (Fin n)) (z : Fin n) :
    List (Fin n) → PhaseFreshBlock n (fun m => List (Fin m))
  | [] => ⟨n, .empty n, []⟩
  | a :: as =>
    let p := phaseFreshMul ys z as
    let m := phaseFreshMask (p.lift a) (ys.map p.lift)
    let z' := m.lift (p.lift z)
    let t := phaseFreshAdd (2*as.length+ys.length+1)
      (z' :: p.outputs.map m.lift) m.outputs z' z'
    ⟨t.size, p.program.then (m.program.then t.program), t.outputs⟩

/-- The physical multiplication layout has one new wire per locked
Boolean instruction and gives exactly the locked bit-list product word. -/
theorem phase_fresh_mul_spec {n : ℕ} (ys : List (Fin n)) (z : Fin n) (xs : List (Fin n))
    (x : Reg n) (hz : x z = false) :
    let q := phaseFreshMul ys z xs
    q.size = n+5*xs.length^2+6*xs.length*ys.length ∧
      phaseReadWires (q.program.run x) q.outputs =
        (binomialBitMul (phaseReadWires x xs) (phaseReadWires x ys)).1 := by
  induction xs with
  | nil =>
    constructor
    · change n = n+5*(0:ℕ)^2+6*0*ys.length
      simp
    · rfl
  | cons a as ih =>
    let p := phaseFreshMul ys z as
    let u := p.program.run x
    let m := phaseFreshMask (p.lift a) (ys.map p.lift)
    let v := m.program.run u
    let z' := m.lift (p.lift z)
    let t := phaseFreshAdd (2*as.length+ys.length+1) (z' :: p.outputs.map m.lift) m.outputs z' z'
    have hzero : v z' = false :=
      (phase_fresh_block_lift_value m u (p.lift z)).trans ((phase_fresh_block_lift_value p x z).trans hz)
    obtain ⟨hpw, hpv⟩ := ih
    obtain ⟨hmw, hmv⟩ := phase_fresh_mask_spec (p.lift a) (ys.map p.lift) u
    obtain ⟨htw, htv⟩ := phase_fresh_add_spec (2*as.length+ys.length+1)
      (z' :: p.outputs.map m.lift) m.outputs z' z' v hzero
    constructor
    · change t.size = n+5*(a::as).length^2+6*(a::as).length*ys.length
      rw [show t.size = m.size+5*(2*as.length+ys.length+1) from htw,
        show m.size = p.size+(ys.map p.lift).length from hmw,
        List.length_map, List.length_cons,
        show p.size = n+5*as.length^2+6*as.length*ys.length from hpw]
      ring
    · have hshift : phaseReadWires v (z' :: p.outputs.map m.lift) =
          false :: (binomialBitMul (phaseReadWires x as) (phaseReadWires x ys)).1 := by
        change v z' :: phaseReadWires v (p.outputs.map m.lift) = _
        rw [hzero, phase_fresh_read_lift m u p.outputs]
        change phaseReadWires u p.outputs = _ at hpv
        rw [hpv]
      have hm : phaseReadWires v m.outputs = (binomialBitMask (x a) (phaseReadWires x ys)).1 := by
        calc
          phaseReadWires v m.outputs = (binomialBitMask (u (p.lift a))
            (phaseReadWires u (ys.map p.lift))).1 := hmv
          _ = _ := by
            change (binomialBitMask (p.program.run x (p.lift a))
              (phaseReadWires (p.program.run x) (ys.map p.lift))).1 = _
            rw [phase_fresh_block_lift_value p x a, phase_fresh_read_lift p x ys]
      change phaseReadWires ((p.program.then (m.program.then t.program)).run x) t.outputs = _
      rw [phase_fresh_then_run, phase_fresh_then_run]
      change phaseReadWires (t.program.run v) t.outputs = _ at htv
      rw [hshift, hm, hzero] at htv
      rw [htv]
      change _ = (binomialBitMul (x a :: phaseReadWires x as) (phaseReadWires x ys)).1
      rw [binomialBitMul]
      simp only [phaseReadWires, List.length_map]

/-- The explicit addressed multiplication decodes to the product of its
input values. -/
theorem phase_fresh_mul_value {n : ℕ} (ys : List (Fin n)) (z : Fin n) (xs : List (Fin n))
    (x : Reg n) (hz : x z = false) :
    let q := phaseFreshMul ys z xs
    binomialBitValue (phaseReadWires (q.program.run x) q.outputs) =
      binomialBitValue (phaseReadWires x xs) * binomialBitValue (phaseReadWires x ys) := by
  dsimp only
  rw [(phase_fresh_mul_spec ys z xs x hz).2]
  exact (binomial_bit_mul _ _).1

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
