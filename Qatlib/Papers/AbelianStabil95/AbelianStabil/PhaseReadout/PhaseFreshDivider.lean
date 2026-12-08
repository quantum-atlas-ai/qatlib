/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshSubtract
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMux
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedDivider

@[expose] public section

/-!
# Physical restoring division for the permutation phase decoder

[Kitaev1995], Theorem 1. An addressed column computes the trial
comparison, subtraction and selection, giving the same fixed-width
quotient and remainder as the Boolean Euclidean reconstruction.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- An addressed pair of a trial quotient bit and a new remainder word. -/
abbrev PhaseDivideColumn (n : ℕ) := Fin n × List (Fin n)

/-- Allocates a comparison, subtraction and mux on three consecutive
address ranges. The remainder has its high trial wire removed. -/
def phaseFreshDivideColumn {n : ℕ} (w : ℕ) (ds trial : List (Fin n)) (z one : Fin n) :
    PhaseFreshBlock n PhaseDivideColumn :=
  let c := phaseFreshCompare (w+1) ds trial z one
  let t := trial.map c.lift
  let s := phaseFreshSubtract (w+1) t (ds.map c.lift) (c.lift z) (c.lift one)
  let m := phaseFreshMux (w+1) (s.outputs.1.take (w+1)) (t.map s.lift)
    (s.lift (c.lift z)) (s.lift c.outputs)
  ⟨m.size, c.program.then (s.program.then m.program), (m.lift (s.lift c.outputs), m.outputs.take w)⟩

/-- A column uses fourteen fresh work wires per trial bit and gives the
same two outputs as the fixed restoring division recurrence. -/
theorem phase_fresh_divide_column_spec {n : ℕ} (w : ℕ) (ds trial : List (Fin n)) (z one : Fin n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshDivideColumn w ds trial z one
    let y := p.program.run x
    let d := phaseReadWires x ds
    let t := phaseReadWires x trial
    let hit := (binomialBitCompare (w+1) d t true).1
    let sub := (binomialBitSubtract (w+1) t d true).1.1.take (w+1)
    p.size = n+14*(w+1) ∧ y p.outputs.1 = hit ∧
      phaseReadWires y p.outputs.2 = (phaseBitMux hit (w+1) sub t).take w := by
  let c := phaseFreshCompare (w+1) ds trial z one
  let t := trial.map c.lift
  let D := ds.map c.lift
  let s := phaseFreshSubtract (w+1) t D (c.lift z) (c.lift one)
  let m := phaseFreshMux (w+1) (s.outputs.1.take (w+1)) (t.map s.lift)
    (s.lift (c.lift z)) (s.lift c.outputs)
  let u := c.program.run x
  let v := s.program.run u
  let hit := (binomialBitCompare (w+1) (phaseReadWires x ds) (phaseReadWires x trial) true).1
  have huz : u (c.lift z) = false := (phase_fresh_block_lift_value c x z).trans hz
  have huo : u (c.lift one) = true := (phase_fresh_block_lift_value c x one).trans hone
  have hvz : v (s.lift (c.lift z)) = false := (phase_fresh_block_lift_value s u _).trans huz
  obtain ⟨hc, hhit⟩ := phase_fresh_compare_spec (w+1) ds trial z one x hz
  change c.size = n+5*(w+1) at hc
  change u c.outputs = _ at hhit
  rw [hone] at hhit
  obtain ⟨hs, hsub⟩ := phase_fresh_subtract_spec (w+1) t D (c.lift z) (c.lift one) u huz
  change s.size = c.size+6*(w+1) at hs
  change (phaseReadWires v s.outputs.1, v s.outputs.2) =
    (binomialBitSubtract (w+1) (phaseReadWires u t) (phaseReadWires u D) (u (c.lift one))).1 at hsub
  have ht : phaseReadWires u t = phaseReadWires x trial := phase_fresh_read_lift c x trial
  have hd : phaseReadWires u D = phaseReadWires x ds := phase_fresh_read_lift c x ds
  rw [ht, hd, huo] at hsub
  have hsv : v (s.lift c.outputs) = hit := (phase_fresh_block_lift_value s u _).trans hhit
  have htrial : phaseReadWires v (t.map s.lift) = phaseReadWires x trial :=
    (phase_fresh_read_lift s u t).trans ht
  obtain ⟨hm, hsel⟩ := phase_fresh_mux_spec (w+1) (s.outputs.1.take (w+1)) (t.map s.lift)
    (s.lift (c.lift z)) (s.lift c.outputs) v hvz
  change m.size = s.size+3*(w+1) at hm
  change phaseReadWires (m.program.run v) m.outputs =
    phaseBitMux (v (s.lift c.outputs)) (w+1) (phaseReadWires v (s.outputs.1.take (w+1)))
      (phaseReadWires v (t.map s.lift)) at hsel
  have hread (j : ℕ) {a : ℕ} (y : Reg a) (xs : List (Fin a)) :
      phaseReadWires y (xs.take j) = (phaseReadWires y xs).take j := by
    simp only [phaseReadWires, List.map_take]
  have hword : phaseReadWires v s.outputs.1 =
      (binomialBitSubtract (w+1) (phaseReadWires x trial) (phaseReadWires x ds) true).1.1 :=
    congrArg Prod.fst hsub
  rw [hsv, htrial, hread, hword] at hsel
  refine ⟨?_, ?_, ?_⟩
  · change m.size = n+14*(w+1)
    omega
  · change (c.program.then (s.program.then m.program)).run x (m.lift (s.lift c.outputs)) = hit
    rw [phase_fresh_then_run, phase_fresh_then_run]
    exact (phase_fresh_block_lift_value m v _).trans hsv
  · change phaseReadWires ((c.program.then (s.program.then m.program)).run x) (m.outputs.take w) = _
    rw [phase_fresh_then_run, phase_fresh_then_run, hread, hsel]

/-- The addressed little-endian quotient and fixed-width remainder. -/
abbrev PhaseDivideWords (n : ℕ) := List (Fin n) × List (Fin n)

/-- Runs each restoring column at fresh addresses, preserving earlier
quotient bits while projecting the trial remainder. -/
def phaseFreshDivmod {n : ℕ} (w : ℕ) (ds : List (Fin n)) (z one : Fin n) :
    List (Fin n) → PhaseFreshBlock n PhaseDivideWords
  | [] => ⟨n, .empty n, ([], List.replicate w z)⟩
  | b :: bs =>
    let p := phaseFreshDivmod w ds z one bs
    let q := phaseFreshDivideColumn w (ds.map p.lift) (p.lift b :: p.outputs.2) (p.lift z) (p.lift one)
    ⟨q.size, p.program.then q.program, (q.outputs.1 :: p.outputs.1.map q.lift, q.outputs.2)⟩

/-- The restoring divider physically realizes all columns of the fixed
Boolean divider with precisely the same count of assigned wires. -/
theorem phase_fresh_divmod_spec {n : ℕ} (w : ℕ) (ds : List (Fin n)) (z one : Fin n)
    (xs : List (Fin n)) (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshDivmod w ds z one xs
    let y := p.program.run x
    let r := phaseFixedDivmod w (phaseReadWires x ds) (phaseReadWires x xs)
    p.size = n+xs.length*(14*(w+1)) ∧
      phaseReadWires y p.outputs.1 = r.quotient ∧ phaseReadWires y p.outputs.2 = r.remainder := by
  induction xs with
  | nil => simp [phaseFreshDivmod, phaseFixedDivmod, phaseReadWires, PhaseFreshProgram.run, hz]
  | cons b bs ih =>
    let p := phaseFreshDivmod w ds z one bs
    let u := p.program.run x
    let trial := p.lift b :: p.outputs.2
    let q := phaseFreshDivideColumn w (ds.map p.lift) trial (p.lift z) (p.lift one)
    let v := q.program.run u
    let r := phaseFixedDivmod w (phaseReadWires x ds) (phaseReadWires x bs)
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
    obtain ⟨hp, hq, hr⟩ := ih
    obtain ⟨hws, hb, hrem⟩ :=
      phase_fresh_divide_column_spec w (ds.map p.lift) trial (p.lift z) (p.lift one) u huz huo
    change q.size = p.size+14*(w+1) at hws
    change p.size = n+bs.length*(14*(w+1)) at hp
    change phaseReadWires u p.outputs.1 = r.quotient at hq
    change phaseReadWires u p.outputs.2 = r.remainder at hr
    have hd : phaseReadWires u (ds.map p.lift) = phaseReadWires x ds := phase_fresh_read_lift p x ds
    have ht : phaseReadWires u trial = x b :: r.remainder := by
      change u (p.lift b) :: phaseReadWires u p.outputs.2 = _
      have hbit : u (p.lift b) = x b := phase_fresh_block_lift_value p x b
      rw [hbit, hr]
    rw [hd, ht] at hb hrem
    refine ⟨?_, ?_, ?_⟩
    · change q.size = n+(bs.length+1)*(14*(w+1))
      rw [hws, hp, Nat.add_mul, one_mul]
      omega
    · change phaseReadWires ((p.program.then q.program).run x) (q.outputs.1 :: p.outputs.1.map q.lift) = _
      rw [phase_fresh_then_run]
      change v q.outputs.1 :: phaseReadWires v (p.outputs.1.map q.lift) = _
      have hprev : phaseReadWires v (p.outputs.1.map q.lift) = r.quotient :=
        (phase_fresh_read_lift q u p.outputs.1).trans hq
      rw [show v q.outputs.1 = _ from hb, hprev]
      rfl
    · change phaseReadWires ((p.program.then q.program).run x) q.outputs.2 = _
      rw [phase_fresh_then_run]
      exact hrem

/-- The clean source-basis divider copies the quotient and remainder
words in that order to a separate contiguous output bank. -/
noncomputable def phaseFreshDivmodCircuit {n : ℕ} (w : ℕ) (ds : List (Fin n)) (z one : Fin n)
    (xs : List (Fin n)) :
    let p := phaseFreshDivmod w ds z one xs
    Circuit (Reg (p.size+(p.outputs.1++p.outputs.2).length)) :=
  let p := phaseFreshDivmod w ds z one xs
  phaseFreshCircuit p.program (p.outputs.1++p.outputs.2).get

/-- On the domain of restoring division, the actual Q circuit has the
stated wire budget, includes both output copies, and makes no queries. -/
theorem phase_fresh_divmod_circuit_resources {n : ℕ} (w : ℕ) (ds : List (Fin n)) (z one : Fin n)
    (xs : List (Fin n)) (x : Reg n) (hz : x z = false) (hone : x one = true)
    (hw : ds.length ≤ w) (hd : 0 < binomialBitValue (phaseReadWires x ds)) :
    let p := phaseFreshDivmod w ds z one xs
    let c := phaseFreshDivmodCircuit w ds z one xs
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      p.size+(p.outputs.1++p.outputs.2).length = n+xs.length*(14*(w+1))+xs.length+w ∧
      GateCount c ≤ 84*xs.length*(w+1)+xs.length+w := by
  let p := phaseFreshDivmod w ds z one xs
  let d := (p.outputs.1++p.outputs.2).length
  let r := phaseFixedDivmod w (phaseReadWires x ds) (phaseReadWires x xs)
  have hD : (phaseReadWires x ds).length ≤ w := by simpa only [phaseReadWires, List.length_map] using hw
  have hr := phase_fixed_divmod_spec w (phaseReadWires x ds) (phaseReadWires x xs) hD hd
  obtain ⟨hs, hq, hm⟩ := phase_fresh_divmod_spec w ds z one xs x hz hone
  change p.size = n+xs.length*(14*(w+1)) at hs
  change phaseReadWires (p.program.run x) p.outputs.1 = r.quotient at hq
  change phaseReadWires (p.program.run x) p.outputs.2 = r.remainder at hm
  have hl (ys : List (Fin p.size)) :
      (phaseReadWires (p.program.run x) ys).length = ys.length := List.length_map ..
  have hlq : p.outputs.1.length = xs.length := by
    rw [← hl, hq]
    simpa only [r, phaseReadWires, List.length_map] using hr.2.2.1
  have hlm : p.outputs.2.length = w := by
    rw [← hl, hm]
    exact hr.2.2.2.1
  have hlen : d = xs.length+w := by
    change (p.outputs.1++p.outputs.2).length = _
    rw [List.length_append, hlq, hlm]
  obtain ⟨hu, hquery, hg⟩ := phase_fresh_circuit_resources p.program (p.outputs.1++p.outputs.2).get
  refine ⟨hu, hquery, ?_, ?_⟩
  · change p.size+d = _
    omega
  · calc
      GateCount (phaseFreshDivmodCircuit w ds z one xs) ≤ 6*(p.size-n)+d := hg
      _ = 84*xs.length*(w+1)+xs.length+w := by
        rw [show p.size-n = xs.length*(14*(w+1)) by omega, hlen]
        ring

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
