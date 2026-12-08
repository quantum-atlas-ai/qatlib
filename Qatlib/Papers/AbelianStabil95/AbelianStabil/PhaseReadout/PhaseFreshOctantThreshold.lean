/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMultiply

@[expose] public section

/-!
# Addressed integer square comparisons for the measured octant

[Kitaev1995], Lemma 10. For unsigned magnitudes `x` and `y`, the two
quadrant thresholds compare `(x+y)^2` with `2*x^2` and `2*y^2`.
This circuit supplies a concrete source-basis word for one comparison.
Swapping the inputs selects the other threshold.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Lifting a word before evaluation does not change its length. -/
private theorem phase_read_wires_length {n : ℕ} (x : Reg n) (ws : List (Fin n)) :
    (phaseReadWires x ws).length = ws.length := List.length_map ..

/-- The allocated word of a product fits the same length bound as the
locked Boolean product. -/
private theorem phase_fresh_mul_width {n : ℕ} (ys : List (Fin n)) (z : Fin n) (xs : List (Fin n))
    (x : Reg n) (hz : x z = false) :
    (phaseFreshMul ys z xs).outputs.length ≤ 2*xs.length+ys.length := by
  have h := (phase_fresh_mul_spec ys z xs x hz).2
  have hb := (binomial_bit_mul (phaseReadWires x xs) (phaseReadWires x ys)).2.1
  rw [← h, phase_read_wires_length, phase_read_wires_length, phase_read_wires_length] at hb
  exact hb

/-- Adds the two magnitude words and squares the result, retaining the
ripple carry from the addition. -/
def phaseFreshSumSquare {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z : Fin n) :
    PhaseFreshBlock n (fun m => List (Fin m)) :=
  let p := phaseFreshAdd k xs ys z z
  let q := phaseFreshMul p.outputs (p.lift z) p.outputs
  ⟨q.size, p.program.then q.program, q.outputs⟩

/-- The sum-square layout uses a fixed quadratic number of work wires
and gives the square of the entire unsigned sum. -/
theorem phase_fresh_sum_square_spec {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z : Fin n)
    (x : Reg n) (hz : x z = false) (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshSumSquare k xs ys z
    r.size = n+5*k+11*(k+1)^2 ∧ r.outputs.length ≤ 3*(k+1) ∧
      binomialBitValue (phaseReadWires (r.program.run x) r.outputs) =
        (binomialBitValue (phaseReadWires x xs)+binomialBitValue (phaseReadWires x ys))^2 := by
  let p := phaseFreshAdd k xs ys z z
  let u := p.program.run x
  let q := phaseFreshMul p.outputs (p.lift z) p.outputs
  have hz' : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  obtain ⟨hs, ha⟩ := phase_fresh_add_spec k xs ys z z x hz
  let X := phaseReadWires x xs
  let Y := phaseReadWires x ys
  have hX : X.length ≤ k := by simpa only [X, phase_read_wires_length] using hx
  have hY : Y.length ≤ k := by simpa only [Y, phase_read_wires_length] using hy
  obtain ⟨hv, hw, _⟩ := binomial_bit_add k X Y false hX hY
  change phaseReadWires u p.outputs = _ at ha
  rw [hz] at ha
  have hval : binomialBitValue (phaseReadWires u p.outputs) = binomialBitValue X+binomialBitValue Y := by
    rw [ha]
    simpa only [Bool.toNat_false, add_zero] using hv
  have hlen : p.outputs.length = k+1 := by
    rw [← phase_read_wires_length u p.outputs, ha]
    exact hw
  have hm := (phase_fresh_mul_spec p.outputs (p.lift z) p.outputs u hz').1
  have hwide := phase_fresh_mul_width p.outputs (p.lift z) p.outputs u hz'
  refine ⟨?_, ?_, ?_⟩
  · change q.size = n+5*k+11*(k+1)^2
    rw [show q.size = _ from hm, hlen, show p.size = n+5*k from hs]
    ring
  · change q.outputs.length ≤ 3*(k+1)
    change q.outputs.length ≤ 2*p.outputs.length+p.outputs.length at hwide
    rw [hlen] at hwide
    omega
  · change binomialBitValue (phaseReadWires ((p.program.then q.program).run x) q.outputs) = _
    rw [phase_fresh_then_run]
    have hh := phase_fresh_mul_value p.outputs (p.lift z) p.outputs u hz'
    change binomialBitValue (phaseReadWires (q.program.run u) q.outputs) = _ at hh
    rw [hh, hval, pow_two]

/-- Compiles the unsigned threshold `(x+y)^2 ≤ 2*x^2`. The left shift of
the square is the placement of a false low wire before its square word. -/
def phaseFreshOctantThreshold {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one : Fin n) :
    PhaseFreshBlock n Fin :=
  let p := phaseFreshSumSquare k xs ys z
  let X := xs.map p.lift
  let q := phaseFreshMul X (p.lift z) X
  let lo := q.lift (p.lift z)
  let hi := q.lift (p.lift one)
  let left := p.outputs.map q.lift
  let right := lo :: q.outputs
  let cmp := phaseFreshCompare (max left.length right.length) left right lo hi
  ⟨cmp.size, p.program.then (q.program.then cmp.program), cmp.outputs⟩

/-- The two-square computation and its comparator use the displayed
quadratic number of fresh wires and compute the exact integer threshold. -/
theorem phase_fresh_octant_threshold_spec {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (z one : Fin n) (x : Reg n) (hz : x z = false) (hone : x one = true)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshOctantThreshold k xs ys z one
    let a := binomialBitValue (phaseReadWires x xs)
    let b := binomialBitValue (phaseReadWires x ys)
    r.size ≤ n+(22*k^2+42*k+26) ∧ (r.program.run x r.outputs = true ↔ (a+b)^2 ≤ 2*a^2) := by
  let p := phaseFreshSumSquare k xs ys z
  let u := p.program.run x
  let X := xs.map p.lift
  let q := phaseFreshMul X (p.lift z) X
  let v := q.program.run u
  let lo := q.lift (p.lift z)
  let hi := q.lift (p.lift one)
  let left := p.outputs.map q.lift
  let right := lo :: q.outputs
  let width := max left.length right.length
  let cmp := phaseFreshCompare width left right lo hi
  let a := binomialBitValue (phaseReadWires x xs)
  let b := binomialBitValue (phaseReadWires x ys)
  have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have hvz : v lo = false := (phase_fresh_block_lift_value q u (p.lift z)).trans huz
  have hvo : v hi = true := (phase_fresh_block_lift_value q u (p.lift one)).trans
    ((phase_fresh_block_lift_value p x one).trans hone)
  obtain ⟨hps, hpl, hpv⟩ := phase_fresh_sum_square_spec k xs ys z x hz hx hy
  have hqs := (phase_fresh_mul_spec X (p.lift z) X u huz).1
  have hql := phase_fresh_mul_width X (p.lift z) X u huz
  have hcs := (phase_fresh_compare_spec width left right lo hi v hvz).1
  have hw : width ≤ 3*(k+1) := by
    change max left.length right.length ≤ _
    apply max_le
    · change (p.outputs.map q.lift).length ≤ _
      rw [List.length_map]
      exact hpl
    · have hqB : q.outputs.length ≤ 2*xs.length+xs.length := by
        change q.outputs.length ≤ _ at hql
        simpa only [X, List.length_map] using hql
      change q.outputs.length+1 ≤ _
      omega
  constructor
  · change cmp.size ≤ n+(22*k^2+42*k+26)
    have hqs' : q.size ≤ p.size+11*k^2 := by
      change q.size = p.size+5*X.length^2+6*X.length*X.length at hqs
      rw [hqs]
      have hx' : X.length ≤ k := by simpa only [X, List.length_map] using hx
      nlinarith only [Nat.pow_le_pow_left hx' 2, Nat.mul_le_mul hx' hx']
    change cmp.size = q.size+5*width at hcs
    change p.size = n+5*k+11*(k+1)^2 at hps
    nlinarith only [hcs, hps, hqs', hw]
  · change ((p.program.then (q.program.then cmp.program)).run x cmp.outputs = true) ↔ _
    rw [phase_fresh_then_run, phase_fresh_then_run]
    have hc := phase_fresh_compare_le width left right lo hi v hvz hvo (le_max_left ..) (le_max_right ..)
    change (cmp.program.run v cmp.outputs = true) ↔ _ at hc
    rw [hc]
    have hleft : binomialBitValue (phaseReadWires v left) = (a+b)^2 := by
      rw [phase_fresh_read_lift q u p.outputs]
      exact hpv
    have hqv := phase_fresh_mul_value X (p.lift z) X u huz
    change binomialBitValue (phaseReadWires v q.outputs) = _ at hqv
    rw [phase_fresh_read_lift p x xs] at hqv
    have hright : binomialBitValue (phaseReadWires v right) = 2*a^2 := by
      change (v lo).toNat+2*binomialBitValue (phaseReadWires v q.outputs) = _
      rw [hvz, Bool.toNat_false, zero_add, hqv, pow_two]
    rw [hleft, hright]

/-- A clean source-basis matrix circuit for the threshold. The output is
one wire appended after the computed and work wires. -/
noncomputable def phaseOctantThresholdCircuit {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (z one : Fin n) : Circuit (Reg ((phaseFreshOctantThreshold k xs ys z one).size+1)) :=
  let r := phaseFreshOctantThreshold k xs ys z one
  phaseFreshCircuit r.program (fun _ : Fin 1 => r.outputs)

/-- This comparator is an actual addressed `Q` word. The displayed bound
is for its source gates, including uncomputation and copying the output. -/
theorem phase_octant_threshold_circuit_resources {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (z one : Fin n) (x : Reg n) (hz : x z = false) (hone : x one = true)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshOctantThreshold k xs ys z one
    let c := phaseOctantThresholdCircuit k xs ys z one
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      r.size+1 ≤ n+22*k^2+42*k+27 ∧ GateCount c ≤ 132*k^2+252*k+157 := by
  let r := phaseFreshOctantThreshold k xs ys z one
  have hs : r.size ≤ n+(22*k^2+42*k+26) := (phase_fresh_octant_threshold_spec k xs ys z one x hz hone hx hy).1
  obtain ⟨hu, hquery, hg⟩ := phase_fresh_circuit_resources r.program (fun _ : Fin 1 => r.outputs)
  refine ⟨hu, hquery, ?_, ?_⟩
  · change r.size+1 ≤ _
    omega
  · change GateCount (phaseFreshCircuit r.program (fun _ : Fin 1 => r.outputs)) ≤ _
    exact hg.trans (by omega)

/-- With zero workspace and output, the addressed threshold circuit
writes the exact unsigned comparison while restoring the initial prefix. -/
theorem phase_octant_threshold_circuit_on_ket {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one : Fin n)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshOctantThreshold k xs ys z one
    ∀ x : Reg (r.size+1),
      let x₀ : Reg n := fun i => x (i.castLE (r.program.bound.trans (Nat.le_succ _)))
      x₀ z = false → x₀ one = true → x (Fin.natAdd r.size (0 : Fin 1)) = false →
      (∀ i : Fin (r.size+1), n ≤ i.val → i.val < r.size → x i = false) →
      ∃ y : Reg (r.size+1),
        Run (1 : Matrix (Reg (r.size+1)) (Reg (r.size+1)) ℂ)
          (phaseOctantThresholdCircuit k xs ys z one) (Ket x) = Ket y ∧
        (∀ i, i.val < r.size → y i = x i) ∧
        (y (Fin.natAdd r.size (0 : Fin 1)) = true ↔
          (binomialBitValue (phaseReadWires x₀ xs)+binomialBitValue (phaseReadWires x₀ ys))^2 ≤
            2*(binomialBitValue (phaseReadWires x₀ xs))^2) := by
  intro r x x₀ hz hone hfalse hwork
  obtain ⟨hrun, hkeep, hres⟩ := phase_fresh_circuit_on_ket r.program (fun _ : Fin 1 => r.outputs) x hwork
  refine ⟨_, hrun, hkeep, ?_⟩
  have h := hres 0
  rw [hfalse, Bool.false_xor] at h
  rw [h]
  exact (phase_fresh_octant_threshold_spec k xs ys z one x₀ hz hone hx hy).2

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
