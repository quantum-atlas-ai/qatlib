/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshRipple

@[expose] public section

/-!
# Addressed fixed-width subtraction for phase reconstruction

[Kitaev1995], Theorem 1. The subtraction used by the restoring divider
places each complemented bit on a fresh wire and reuses the five-gate
adder cell. The final carry is retained separately from the difference.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Complements the second input on a new wire, then applies the addressed adder cell. -/
def phaseFreshSubtractCell {n : ℕ} (a b c : Fin n) :
    PhaseFreshBlock n (fun m => Fin m × Fin m) :=
  let p := phaseFreshAdderCell a.castSucc (Fin.last n) c.castSucc
  ⟨p.size, (PhaseFreshProgram.push (.empty n) (.unary true b)).then p.program, p.outputs⟩

/-- Reading the two subtractor result wires gives the full adder with
the second input complemented. -/
private theorem phase_fresh_subtract_cell_eval {n : ℕ} (a b c : Fin n) (x : Reg n) :
    let p := phaseFreshSubtractCell a b c
    let y := p.program.run x
    (y p.outputs.1, y p.outputs.2) = binomialFullAdder (x a) (!(x b)) (x c) := by
  let p := phaseFreshAdderCell a.castSucc (Fin.last n) c.castSucc
  let z : Reg (n+1) := Fin.snoc x (true ^^ x b)
  change (((PhaseFreshProgram.push (.empty n) (.unary true b)).then p.program).run x p.outputs.1,
    ((PhaseFreshProgram.push (.empty n) (.unary true b)).then p.program).run x p.outputs.2) = _
  rw [phase_fresh_then_run]
  change (p.program.run z p.outputs.1, p.program.run z p.outputs.2) = _
  have h := phase_fresh_adder_cell_eval a.castSucc (Fin.last n) c.castSucc z
  change (p.program.run z p.outputs.1, p.program.run z p.outputs.2) = _ at h
  rw [h]
  change binomialFullAdder
    ((Fin.snoc x (true ^^ x b) : Reg (n+1)) a.castSucc)
    ((Fin.snoc x (true ^^ x b) : Reg (n+1)) (Fin.last n))
    ((Fin.snoc x (true ^^ x b) : Reg (n+1)) c.castSucc) = _
  rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc, Bool.true_xor]

/-- The physical width-bounded subtractor returns the difference word
and the final carry on separate addresses. -/
def phaseFreshSubtract : (k : ℕ) → {n : ℕ} → List (Fin n) → List (Fin n) → Fin n → Fin n →
    PhaseFreshBlock n (fun m => List (Fin m) × Fin m)
  | 0, n, _, _, _, c => ⟨n, .empty n, ([], c)⟩
  | k+1, _, xs, ys, z, c =>
    let p := phaseFreshSubtractCell (xs.headD z) (ys.headD z) c
    let q := phaseFreshSubtract k (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs.2
    ⟨q.size, p.program.then q.program, (q.lift p.outputs.1 :: q.outputs.1, q.outputs.2)⟩

/-- The addressed subtractor uses six fresh work wires per column and
matches both outputs of the locked Boolean subtraction program. -/
theorem phase_fresh_subtract_spec (k : ℕ) {n : ℕ} (xs ys : List (Fin n)) (z c : Fin n)
    (x : Reg n) (hz : x z = false) :
    let r := phaseFreshSubtract k xs ys z c
    let y := r.program.run x
    r.size = n+6*k ∧
      (phaseReadWires y r.outputs.1, y r.outputs.2) =
        (binomialBitSubtract k (phaseReadWires x xs) (phaseReadWires x ys) (x c)).1 := by
  induction k generalizing n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    let p := phaseFreshSubtractCell (xs.headD z) (ys.headD z) c
    let u := p.program.run x
    let q := phaseFreshSubtract k (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs.2
    let v := q.program.run u
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    obtain ⟨hs, hv⟩ := ih (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) p.outputs.2 u huz
    let f := binomialFullAdder ((phaseReadWires x xs).headD false)
      (!((phaseReadWires x ys).headD false)) (x c)
    have hf : (u p.outputs.1, u p.outputs.2) = f := by
      have h := phase_fresh_subtract_cell_eval (xs.headD z) (ys.headD z) c x
      change (u p.outputs.1, u p.outputs.2) = _ at h
      rw [phase_read_wires_head x xs z hz, phase_read_wires_head x ys z hz] at h
      exact h
    change q.size = p.size+6*k at hs
    change (phaseReadWires v q.outputs.1, v q.outputs.2) = _ at hv
    rw [phase_read_wires_lift_tail p x xs, phase_read_wires_lift_tail p x ys,
      show u p.outputs.2 = f.2 from congrArg Prod.snd hf] at hv
    constructor
    · change q.size = n+6*(k+1)
      rw [hs]
      change n+6+6*k = n+6*(k+1)
      omega
    · change (phaseReadWires ((p.program.then q.program).run x) (q.lift p.outputs.1 :: q.outputs.1),
        (p.program.then q.program).run x q.outputs.2) = _
      rw [phase_fresh_then_run]
      change (v (q.lift p.outputs.1) :: phaseReadWires v q.outputs.1, v q.outputs.2) = _
      have hl : v (q.lift p.outputs.1) = f.1 :=
        (phase_fresh_block_lift_value q u p.outputs.1).trans (congrArg Prod.fst hf)
      rw [hl]
      exact congrArg (fun t : List Bool × Bool => (f.1 :: t.1, t.2)) hv

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
