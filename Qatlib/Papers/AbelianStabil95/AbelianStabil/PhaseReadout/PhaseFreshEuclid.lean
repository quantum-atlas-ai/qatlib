/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshDivider
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedDigits

@[expose] public section

/-!
# Fixed Euclidean steps at physical wire addresses

[Kitaev1995], Theorem 1. The activity flag, safe divisor selection and
restoring division for each scheduled quotient are one addressed program.
An inactive slot divides by one and retains its false flag.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- An OR for each input wire, starting at the designated zero wire. -/
def phaseFreshAny {n : ℕ} (z : Fin n) : List (Fin n) → PhaseFreshBlock n Fin
  | [] => ⟨n, .empty n, z⟩
  | a :: as =>
    let p := phaseFreshAny z as
    ⟨p.size+1, p.program.push (.binary .or (p.lift a) p.outputs), Fin.last p.size⟩

/-- The addressed OR reduction matches the locked nonzero test. -/
theorem phase_fresh_any_spec {n : ℕ} (z : Fin n) (xs : List (Fin n)) (x : Reg n)
    (hz : x z = false) :
    let p := phaseFreshAny z xs
    p.size = n+xs.length ∧ p.program.run x p.outputs = (binomialBitAny (phaseReadWires x xs)).1 := by
  induction xs with
  | nil => exact ⟨rfl, hz⟩
  | cons a as ih =>
    let p := phaseFreshAny z as
    let u := p.program.run x
    obtain ⟨hw, h⟩ := ih
    constructor
    · change p.size+1 = _
      rw [show p.size = n+as.length from hw]
      rfl
    · change (Fin.snoc u (u (p.lift a) || u p.outputs) : Reg (p.size+1)) (Fin.last p.size) = _
      rw [Fin.snoc_last]
      have hinput : u (p.lift a) = x a := phase_fresh_block_lift_value p x a
      change u p.outputs = _ at h
      rw [hinput, h]
      rfl

/-- Addresses of one quotient digit and the flag identifying a live slot. -/
structure PhaseEuclidDigit (n : ℕ) where
  active : Fin n
  quotient : List (Fin n)

/-- A quotient slot also exposes the two inputs to the next Euclidean step. -/
structure PhaseEuclidAddresses (n : ℕ) where
  digit : PhaseEuclidDigit n
  nextA : List (Fin n)
  nextB : List (Fin n)

/-- Marks the original divisor, replaces zero by one in the physical
divider, and retains the original divisor for the next step. -/
def phaseFreshEuclidStep {n : ℕ} (w : ℕ) (a b : List (Fin n)) (z one : Fin n) :
    PhaseFreshBlock n PhaseEuclidAddresses :=
  let p := phaseFreshAny z b
  let q := phaseFreshMux w (b.map p.lift) [p.lift one] (p.lift z) p.outputs
  let r := phaseFreshDivmod w q.outputs (q.lift (p.lift z)) (q.lift (p.lift one))
    ((a.map p.lift).map q.lift)
  ⟨r.size, p.program.then (q.program.then r.program),
    ⟨⟨r.lift (q.lift p.outputs), r.outputs.1⟩, ((b.map p.lift).map q.lift).map r.lift, r.outputs.2⟩⟩

set_option maxHeartbeats 450000 in
/-- One addressed Euclidean slot agrees with the fixed Boolean stage
and has the same width-based working space budget. -/
theorem phase_fresh_euclid_step_spec {n : ℕ} (w : ℕ) (a b : List (Fin n)) (z one : Fin n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshEuclidStep w a b z one
    let y := p.program.run x
    let A := phaseReadWires x a
    let B := phaseReadWires x b
    let live := (binomialBitAny B).1
    let div := phaseFixedDivmod w (phaseBitMux live w B [true]) A
    p.size = n+b.length+3*w+a.length*(14*(w+1)) ∧
      y p.outputs.digit.active = live ∧
      phaseReadWires y p.outputs.digit.quotient = div.quotient ∧
      phaseReadWires y p.outputs.nextA = B ∧ phaseReadWires y p.outputs.nextB = div.remainder := by
  let p := phaseFreshAny z b
  let u := p.program.run x
  let q := phaseFreshMux w (b.map p.lift) [p.lift one] (p.lift z) p.outputs
  let v := q.program.run u
  let A := (a.map p.lift).map q.lift
  let B := (b.map p.lift).map q.lift
  let r := phaseFreshDivmod w q.outputs (q.lift (p.lift z)) (q.lift (p.lift one)) A
  let y := r.program.run v
  let live := (binomialBitAny (phaseReadWires x b)).1
  let divisor := phaseBitMux live w (phaseReadWires x b) [true]
  let div := phaseFixedDivmod w divisor (phaseReadWires x a)
  have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have huv : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
  have hvz : v (q.lift (p.lift z)) = false := (phase_fresh_block_lift_value q u _).trans huz
  have hvo : v (q.lift (p.lift one)) = true := (phase_fresh_block_lift_value q u _).trans huv
  obtain ⟨hp, hlive⟩ := phase_fresh_any_spec z b x hz
  change p.size = n+b.length at hp
  change u p.outputs = live at hlive
  obtain ⟨hq, hsel⟩ := phase_fresh_mux_spec w (b.map p.lift) [p.lift one] (p.lift z) p.outputs u huz
  change q.size = p.size+3*w at hq
  change phaseReadWires v q.outputs = phaseBitMux (u p.outputs) w
    (phaseReadWires u (b.map p.lift)) [u (p.lift one)] at hsel
  rw [hlive, phase_fresh_read_lift, huv] at hsel
  have hA : phaseReadWires v A = phaseReadWires x a :=
    (phase_fresh_read_lift q u (a.map p.lift)).trans (phase_fresh_read_lift p x a)
  have hB : phaseReadWires v B = phaseReadWires x b :=
    (phase_fresh_read_lift q u (b.map p.lift)).trans (phase_fresh_read_lift p x b)
  obtain ⟨hr, hqout, hrout⟩ := phase_fresh_divmod_spec w q.outputs
    (q.lift (p.lift z)) (q.lift (p.lift one)) A v hvz hvo
  change r.size = q.size+A.length*(14*(w+1)) at hr
  have hlen : A.length = a.length := by simp only [A, List.length_map]
  rw [hlen] at hr
  rw [hsel, hA] at hqout hrout
  have hrun : (p.program.then (q.program.then r.program)).run x = y := by
    rw [phase_fresh_then_run, phase_fresh_then_run]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change r.size = _
    omega
  · change (p.program.then (q.program.then r.program)).run x (r.lift (q.lift p.outputs)) = live
    rw [hrun]
    exact (phase_fresh_block_lift_value r v _).trans ((phase_fresh_block_lift_value q u _).trans hlive)
  · change phaseReadWires ((p.program.then (q.program.then r.program)).run x) r.outputs.1 = div.quotient
    rw [hrun]
    exact hqout
  · change phaseReadWires ((p.program.then (q.program.then r.program)).run x) (B.map r.lift) = phaseReadWires x b
    rw [hrun]
    exact (phase_fresh_read_lift r v B).trans hB
  · change phaseReadWires ((p.program.then (q.program.then r.program)).run x) r.outputs.2 = div.remainder
    rw [hrun]
    exact hrout

/-- Interprets the flag and quotient wires as the Boolean digit slot. -/
def phaseReadEuclidDigit {n : ℕ} (x : Reg n) (q : PhaseEuclidDigit n) : Bool × List Bool :=
  (x q.active, phaseReadWires x q.quotient)

/-- Executes the scheduled quotient slots. It keeps each flag and
quotient in fresh positions while threading the two next operands. -/
def phaseFreshEuclidDigits (w : ℕ) : (fuel : ℕ) → {n : ℕ} → List (Fin n) → List (Fin n) →
    Fin n → Fin n → PhaseFreshBlock n (fun m => List (PhaseEuclidDigit m))
  | 0, n, _, _, _, _ => ⟨n, .empty n, []⟩
  | fuel+1, _, a, b, z, one =>
    let p := phaseFreshEuclidStep w a b z one
    let t := phaseFreshEuclidDigits w fuel p.outputs.nextA p.outputs.nextB (p.lift z) (p.lift one)
    let head := p.outputs.digit
    ⟨t.size, p.program.then t.program, ⟨t.lift head.active, head.quotient.map t.lift⟩ :: t.outputs⟩

/-- Every restoring-division remainder has the scheduled width. -/
private theorem phase_fixed_remainder_length (w : ℕ) (a b : List Bool) :
    (phaseFixedDivmod w b a).remainder.length = w := by
  cases a
  · simp [phaseFixedDivmod]
  · simp [phaseFixedDivmod, phase_bit_mux_length, List.length_take]

set_option maxHeartbeats 550000 in
/-- The complete addressed quotient array has exactly the fixed Euclidean
word semantics and its physical workspace budget is the Boolean ledger
for all scheduled slots, including inactive slots. -/
theorem phase_fresh_euclid_digits_spec {n : ℕ} (w fuel : ℕ) (a b : List (Fin n)) (z one : Fin n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) (ha : a.length = w) (hb : b.length = w) :
    let p := phaseFreshEuclidDigits w fuel a b z one
    p.size = n+fuel*(14*w^2+18*w) ∧
      p.outputs.map (phaseReadEuclidDigit (p.program.run x)) =
        (phaseFixedDigits w fuel (phaseReadWires x a) (phaseReadWires x b)).1 := by
  induction fuel generalizing n with
  | zero =>
    constructor
    · change n = n+0*(14*w^2+18*w)
      simp
    · rfl
  | succ fuel ih =>
    let p := phaseFreshEuclidStep w a b z one
    let u := p.program.run x
    let t := phaseFreshEuclidDigits w fuel p.outputs.nextA p.outputs.nextB (p.lift z) (p.lift one)
    let v := t.program.run u
    let d := p.outputs.digit
    let A := phaseReadWires x a
    let B := phaseReadWires x b
    let live := (binomialBitAny B).1
    let div := phaseFixedDivmod w (phaseBitMux live w B [true]) A
    obtain ⟨hp, hf, hquo, hA, hB⟩ := phase_fresh_euclid_step_spec w a b z one x hz hone
    change p.size = n+b.length+3*w+a.length*(14*(w+1)) at hp
    change phaseReadWires u p.outputs.nextA = B at hA
    change phaseReadWires u p.outputs.nextB = div.remainder at hB
    have hlA : p.outputs.nextA.length = w := by
      have h := congrArg List.length hA
      simpa only [phaseReadWires, List.length_map, B, hb] using h
    have hlB : p.outputs.nextB.length = w := by
      have h := congrArg List.length hB
      simpa only [phaseReadWires, List.length_map, div, phase_fixed_remainder_length] using h
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
    obtain ⟨ht, hs⟩ := ih p.outputs.nextA p.outputs.nextB (p.lift z) (p.lift one) u huz huo hlA hlB
    change t.size = p.size+fuel*(14*w^2+18*w) at ht
    change t.outputs.map (phaseReadEuclidDigit v) =
      (phaseFixedDigits w fuel (phaseReadWires u p.outputs.nextA) (phaseReadWires u p.outputs.nextB)).1 at hs
    rw [hA, hB] at hs
    constructor
    · change t.size = n+(fuel+1)*(14*w^2+18*w)
      rw [ht, hp, ha, hb]
      ring
    · change (⟨t.lift d.active, d.quotient.map t.lift⟩ :: t.outputs).map
        (phaseReadEuclidDigit ((p.program.then t.program).run x)) =
          (live, div.quotient) :: (phaseFixedDigits w fuel B div.remainder).1
      rw [phase_fresh_then_run]
      change (v (t.lift d.active), phaseReadWires v (d.quotient.map t.lift)) ::
        t.outputs.map (phaseReadEuclidDigit v) = _
      have hf' : v (t.lift d.active) = live := (phase_fresh_block_lift_value t u _).trans hf
      have hq' : phaseReadWires v (d.quotient.map t.lift) = div.quotient :=
        (phase_fresh_read_lift t u _).trans hquo
      rw [hf', hq', hs]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
