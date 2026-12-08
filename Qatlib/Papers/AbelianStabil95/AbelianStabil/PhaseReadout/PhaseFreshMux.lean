/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshRipple
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateScan

@[expose] public section

/-!
# Addressed bit-word selection for phase reconstruction

[Kitaev1995], Theorem 1. The restoring divider and the candidate scan
use the same Boolean multiplexer. The addressed program reserves one
wire for each of its three Boolean operations per selected bit.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Two XOR gates around an AND gate select a single addressed bit. -/
def phaseFreshMuxCell {n : ℕ} (choose a b : Fin n) : PhaseFreshBlock n Fin :=
  let p₁ := (PhaseFreshProgram.empty n).push (.binary .xor a b)
  let p₂ := p₁.push (.binary .and choose.castSucc (Fin.last n))
  let p₃ := p₂.push (.binary .xor b.castSucc.castSucc (Fin.last (n+1)))
  ⟨n+3, p₃, Fin.last (n+2)⟩

/-- The addressed cell computes the Boolean formula in the word mux. -/
private theorem phase_fresh_mux_cell_eval {n : ℕ} (choose a b : Fin n) (x : Reg n) :
    let p := phaseFreshMuxCell choose a b
    p.program.run x p.outputs = (x b ^^ (x choose && (x a ^^ x b))) := by
  simp only [phaseFreshMuxCell, PhaseFreshProgram.run, PhaseFreshGate.eval, PhaseBoolBinary.eval,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- Selects a fixed-width word, using the same selector and zero-padding
wire at every column. -/
def phaseFreshMux : (k : ℕ) → {n : ℕ} → List (Fin n) → List (Fin n) → Fin n → Fin n →
    PhaseFreshBlock n (fun m => List (Fin m))
  | 0, n, _, _, _, _ => ⟨n, .empty n, []⟩
  | k+1, _, xs, ys, z, c =>
    let p := phaseFreshMuxCell c (xs.headD z) (ys.headD z)
    let q := phaseFreshMux k (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) (p.lift c)
    ⟨q.size, p.program.then q.program, q.lift p.outputs :: q.outputs⟩

/-- Selection agrees bit for bit with the Boolean program already used
by the continued-fraction decoder, and uses exactly three fresh wires per bit. -/
theorem phase_fresh_mux_spec (k : ℕ) {n : ℕ} (xs ys : List (Fin n)) (z c : Fin n)
    (x : Reg n) (hz : x z = false) :
    let r := phaseFreshMux k xs ys z c
    r.size = n+3*k ∧ phaseReadWires (r.program.run x) r.outputs =
      phaseBitMux (x c) k (phaseReadWires x xs) (phaseReadWires x ys) := by
  induction k generalizing n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    let p := phaseFreshMuxCell c (xs.headD z) (ys.headD z)
    let u := p.program.run x
    let q := phaseFreshMux k (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) (p.lift c)
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    have huc : u (p.lift c) = x c := phase_fresh_block_lift_value p x c
    obtain ⟨hs, hv⟩ := ih (xs.tail.map p.lift) (ys.tail.map p.lift) (p.lift z) (p.lift c) u huz
    have h := phase_fresh_mux_cell_eval c (xs.headD z) (ys.headD z) x
    change u p.outputs = _ at h
    rw [phase_read_wires_head x xs z hz, phase_read_wires_head x ys z hz] at h
    change q.size = p.size+3*k at hs
    change phaseReadWires (q.program.run u) q.outputs = _ at hv
    rw [huc, phase_read_wires_lift_tail p x xs, phase_read_wires_lift_tail p x ys] at hv
    constructor
    · change q.size = n+3*(k+1)
      rw [hs]
      change n+3+3*k = n+3*(k+1)
      omega
    · change phaseReadWires ((p.program.then q.program).run x) (q.lift p.outputs :: q.outputs) = _
      rw [phase_fresh_then_run]
      change q.program.run u (q.lift p.outputs) :: phaseReadWires (q.program.run u) q.outputs = _
      rw [phase_fresh_block_lift_value q u p.outputs, h, hv]
      rfl

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
