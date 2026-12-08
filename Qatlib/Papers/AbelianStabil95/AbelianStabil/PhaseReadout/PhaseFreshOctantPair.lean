/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshOctantThreshold

@[expose] public section

/-!
# Both addressed square tests for the measured octant

[Kitaev1995], Lemma 10. The two Boolean results can be used by the
signed octant decision logic. This module takes the unsigned magnitude
words and produces both square comparison bits in one clean source-basis
circuit.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Computes both thresholds by exchanging the inputs for the second
test and reserving disjoint workspace at each stage. -/
def phaseFreshOctantPair {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one : Fin n) :
    PhaseFreshBlock n (fun m => Fin 2 → Fin m) :=
  let p := phaseFreshOctantThreshold k xs ys z one
  let q := phaseFreshOctantThreshold k (ys.map p.lift) (xs.map p.lift) (p.lift z) (p.lift one)
  ⟨q.size, p.program.then q.program, Fin.cases (q.lift p.outputs) (fun _ => q.outputs)⟩

/-- The two addresses give the inclusive comparisons with the horizontal
and vertical axis thresholds respectively. -/
theorem phase_fresh_octant_pair_spec {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (z one : Fin n) (x : Reg n) (hz : x z = false) (hone : x one = true)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshOctantPair k xs ys z one
    let a := binomialBitValue (phaseReadWires x xs)
    let b := binomialBitValue (phaseReadWires x ys)
    r.size ≤ n+(44*k^2+84*k+52) ∧
      ((r.program.run x) (r.outputs 0) = true ↔ (a+b)^2 ≤ 2*a^2) ∧
      ((r.program.run x) (r.outputs 1) = true ↔ (a+b)^2 ≤ 2*b^2) := by
  let p := phaseFreshOctantThreshold k xs ys z one
  let q := phaseFreshOctantThreshold k (ys.map p.lift) (xs.map p.lift) (p.lift z) (p.lift one)
  let v := p.program.run x
  have hvz : v (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have hvo : v (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
  obtain ⟨hsize₀, htest₀⟩ := phase_fresh_octant_threshold_spec k xs ys z one x hz hone hx hy
  obtain ⟨hsize₁, htest₁⟩ := phase_fresh_octant_threshold_spec k (ys.map p.lift) (xs.map p.lift)
    (p.lift z) (p.lift one) v hvz hvo (by simpa only [List.length_map] using hy)
    (by simpa only [List.length_map] using hx)
  refine ⟨?_, ?_, ?_⟩
  · change q.size ≤ _
    change p.size ≤ n+(22*k^2+42*k+26) at hsize₀
    change q.size ≤ p.size+(22*k^2+42*k+26) at hsize₁
    omega
  · change (p.program.then q.program).run x (q.lift p.outputs) = true ↔ _
    rw [phase_fresh_then_run, phase_fresh_block_lift_value]
    exact htest₀
  · change (p.program.then q.program).run x q.outputs = true ↔ _
    rw [phase_fresh_then_run]
    change (q.program.run v q.outputs = true) ↔
      (binomialBitValue (phaseReadWires v (ys.map p.lift))+
        binomialBitValue (phaseReadWires v (xs.map p.lift)))^2 ≤
        2*(binomialBitValue (phaseReadWires v (ys.map p.lift)))^2 at htest₁
    have h₀ : phaseReadWires v (xs.map p.lift) = phaseReadWires x xs := phase_fresh_read_lift p x xs
    have h₁ : phaseReadWires v (ys.map p.lift) = phaseReadWires x ys := phase_fresh_read_lift p x ys
    rw [h₀, h₁, add_comm (binomialBitValue (phaseReadWires x ys))] at htest₁
    exact htest₁

/-- The source-basis circuit with two appended threshold result wires. -/
noncomputable def phaseOctantPairCircuit {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one : Fin n) :
    Circuit (Reg ((phaseFreshOctantPair k xs ys z one).size+2)) :=
  let r := phaseFreshOctantPair k xs ys z one
  phaseFreshCircuit r.program r.outputs

/-- The two-threshold word uses at most the given number of actual
gates and wires, and introduces zero calls to the underlying permutation. -/
theorem phase_octant_pair_circuit_resources {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one : Fin n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshOctantPair k xs ys z one
    let c := phaseOctantPairCircuit k xs ys z one
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      r.size+2 ≤ n+44*k^2+84*k+54 ∧ GateCount c ≤ 264*k^2+504*k+314 := by
  let r := phaseFreshOctantPair k xs ys z one
  have hs : r.size ≤ n+(44*k^2+84*k+52) :=
    (phase_fresh_octant_pair_spec k xs ys z one x hz hone hx hy).1
  obtain ⟨hu, hq, hg⟩ := phase_fresh_circuit_resources r.program r.outputs
  refine ⟨hu, hq, ?_, ?_⟩
  · change r.size+2 ≤ _
    omega
  · change GateCount (phaseFreshCircuit r.program r.outputs) ≤ _
    exact hg.trans (by omega)

/-- The two threshold bits are written to the zero result bank, with
the input wires and work wires restored individually. -/
theorem phase_octant_pair_circuit_on_ket {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one : Fin n)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshOctantPair k xs ys z one
    ∀ x : Reg (r.size+2),
      let x₀ : Reg n := fun i => x (i.castLE (r.program.bound.trans (Nat.le_add_right r.size 2)))
      let a := binomialBitValue (phaseReadWires x₀ xs)
      let b := binomialBitValue (phaseReadWires x₀ ys)
      x₀ z = false → x₀ one = true →
      (∀ j : Fin 2, x (Fin.natAdd r.size j) = false) →
      (∀ i : Fin (r.size+2), n ≤ i.val → i.val < r.size → x i = false) →
      ∃ y : Reg (r.size+2),
        Run (1 : Matrix (Reg (r.size+2)) (Reg (r.size+2)) ℂ)
          (phaseOctantPairCircuit k xs ys z one) (Ket x) = Ket y ∧
        (∀ i, i.val < r.size → y i = x i) ∧
        (y (Fin.natAdd r.size (0 : Fin 2)) = true ↔ (a+b)^2 ≤ 2*a^2) ∧
        (y (Fin.natAdd r.size (1 : Fin 2)) = true ↔ (a+b)^2 ≤ 2*b^2) := by
  intro r x x₀ a b hz hone hclear hwork
  obtain ⟨hrun, hkeep, hres⟩ := phase_fresh_circuit_on_ket r.program r.outputs x hwork
  obtain ⟨_, h₀, h₁⟩ := phase_fresh_octant_pair_spec k xs ys z one x₀ hz hone hx hy
  refine ⟨_, hrun, hkeep, ?_, ?_⟩
  · have h := hres 0
    rw [hclear 0, Bool.false_xor] at h
    rw [h]
    exact h₀
  · have h := hres 1
    rw [hclear 1, Bool.false_xor] at h
    rw [h]
    exact h₁

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
