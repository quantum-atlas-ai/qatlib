/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMultiply
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationContinuants

@[expose] public section

/-!
# Addressed continuant registers

[Kitaev1995], Theorem 1. Multiplication, addition, and the low-address
projection evaluate a fixed-width continued-fraction prefix directly on
Boolean wires.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The two continuant registers occupy a pair of addressed bit words. -/
abbrev PhaseContinuantAddresses (n : ℕ) := List (Fin n) × List (Fin n)

/-- Evaluates one continuant with exactly the bit program's order of
multiplications, additions, and width projections. -/
def phaseFreshContinuant {n : ℕ} (w : ℕ) (z one : Fin n) :
    List (List (Fin n)) → PhaseFreshBlock n PhaseContinuantAddresses
  | [] => ⟨n, .empty n, ([one].take w, [])⟩
  | d :: ds =>
    let p := phaseFreshContinuant w z one ds
    let q := phaseFreshMul p.outputs.1 (p.lift z) (d.map p.lift)
    let b := p.outputs.2.map q.lift
    let zero := q.lift (p.lift z)
    let t := phaseFreshAdd (max q.outputs.length b.length) q.outputs b zero zero
    ⟨t.size, p.program.then (q.program.then t.program),
      (t.outputs.take w, (p.outputs.1.map q.lift).map t.lift)⟩

set_option maxHeartbeats 550000 in
/-- The physical fold agrees with the Boolean continuant on both
registers and allocates exactly its counted Boolean work. -/
theorem phase_fresh_continuant_spec {n : ℕ} (w : ℕ) (z one : Fin n) (ds : List (List (Fin n)))
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshContinuant w z one ds
    let y := p.program.run x
    let B := bitContinuant w (ds.map (phaseReadWires x))
    p.size = n+B.2 ∧
      phaseReadWires y p.outputs.1 = B.1.1 ∧ phaseReadWires y p.outputs.2 = B.1.2 := by
  induction ds with
  | nil =>
    constructor
    · rfl
    · constructor
      · change List.map x ([one].take w) = [true].take w
        rw [List.map_take]
        simp [hone]
      · rfl
  | cons d ds ih =>
    let p := phaseFreshContinuant w z one ds
    let u := p.program.run x
    let U := bitContinuant w (ds.map (phaseReadWires x))
    let q := phaseFreshMul p.outputs.1 (p.lift z) (d.map p.lift)
    let v := q.program.run u
    let b := p.outputs.2.map q.lift
    let zero := q.lift (p.lift z)
    let m := max q.outputs.length b.length
    let t := phaseFreshAdd m q.outputs b zero zero
    let y := t.program.run v
    let D := phaseReadWires x d
    let P := binomialBitMul D U.1.1
    let S := phaseBitAdd P.1 U.1.2
    obtain ⟨hp, hu₁, hu₂⟩ := ih
    change p.size = n+U.2 at hp
    change phaseReadWires u p.outputs.1 = U.1.1 at hu₁
    change phaseReadWires u p.outputs.2 = U.1.2 at hu₂
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    have hvz : v zero = false := (phase_fresh_block_lift_value q u _).trans huz
    obtain ⟨hq, hv₁⟩ := phase_fresh_mul_spec p.outputs.1 (p.lift z) (d.map p.lift) u huz
    change q.size = p.size+5*(d.map p.lift).length^2+6*(d.map p.lift).length*p.outputs.1.length at hq
    change phaseReadWires v q.outputs =
      (binomialBitMul (phaseReadWires u (d.map p.lift)) (phaseReadWires u p.outputs.1)).1 at hv₁
    have hd : phaseReadWires u (d.map p.lift) = D := phase_fresh_read_lift p x d
    rw [hd, hu₁] at hv₁
    have hb : phaseReadWires v b = U.1.2 := (phase_fresh_read_lift q u p.outputs.2).trans hu₂
    have hm : m = max P.1.length U.1.2.length := by
      have hf := congrArg List.length hv₁
      have hg := congrArg List.length hb
      change (q.outputs.map v).length = P.1.length at hf
      change (b.map v).length = U.1.2.length at hg
      rw [List.length_map] at hf hg
      exact congrArg₂ max hf hg
    obtain ⟨ht, hsum⟩ := phase_fresh_add_spec m q.outputs b zero zero v hvz
    change t.size = q.size+5*m at ht
    change phaseReadWires y t.outputs =
      (binomialBitAdd m (phaseReadWires v q.outputs) (phaseReadWires v b) (v zero)).1 at hsum
    rw [hv₁, hb, hvz, hm] at hsum
    have hrew : (p.program.then (q.program.then t.program)).run x = y := by
      rw [phase_fresh_then_run, phase_fresh_then_run]
    refine ⟨?_, ?_, ?_⟩
    · change t.size = n+(P.2+S.2+U.2)
      have hD : D.length = d.length := List.length_map ..
      have hU : U.1.1.length = p.outputs.1.length := by
        rw [← hu₁]
        exact List.length_map ..
      have hP : P.2 = 5*d.length^2+6*d.length*p.outputs.1.length := by
        have h := (binomial_bit_mul D U.1.1).2.2
        rw [hD, hU] at h
        exact h
      have hS : S.2 = 5*m := by
        rw [hm]
        exact (phase_bit_add_spec P.1 U.1.2).2.2
      have hq' : q.size = p.size+P.2 := by
        rw [hq, List.length_map, hP]
        omega
      omega
    · change phaseReadWires ((p.program.then (q.program.then t.program)).run x) (t.outputs.take w) =
        S.1.take w
      rw [hrew]
      change (t.outputs.take w).map y = _
      rw [List.map_take]
      exact congrArg (fun l : List Bool => l.take w) hsum
    · change phaseReadWires ((p.program.then (q.program.then t.program)).run x)
        ((p.outputs.1.map q.lift).map t.lift) = U.1.1
      rw [hrew]
      exact (phase_fresh_read_lift t v (p.outputs.1.map q.lift)).trans
        ((phase_fresh_read_lift q u p.outputs.1).trans hu₁)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
