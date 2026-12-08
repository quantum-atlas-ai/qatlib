/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshRipple
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseSampleCountBits

@[expose] public section

/-!
# Physical population count for the Hadamard samples

[Kitaev1995], Lemma 10. The two sample counts use balanced trees of
addressed adders. This construction follows the fixed Boolean tree
whose size is linear in the number of samples.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Assigns the adders of the balanced population count to consecutive
fresh address ranges. A one-leaf tree only reads an existing input wire. -/
def phaseFreshPopulationCount : (k : ℕ) → {n : ℕ} → List (Fin n) → Fin n →
    PhaseFreshBlock n (fun m => List (Fin m))
  | 0, n, xs, z => ⟨n, .empty n, [xs.headD z]⟩
  | k+1, _, xs, z =>
    let p := phaseFreshPopulationCount k (xs.take (2^k)) z
    let q := phaseFreshPopulationCount k ((xs.drop (2^k)).map p.lift) (p.lift z)
    let z' := q.lift (p.lift z)
    let r := phaseFreshAdd (k+1) (p.outputs.map q.lift) q.outputs z' z'
    ⟨r.size, p.program.then (q.program.then r.program), r.outputs⟩

/-- The addressed count gives the exact Boolean tree result and assigns
one workspace wire per Boolean gate in that tree. -/
theorem phase_fresh_population_count_spec (k : ℕ) {n : ℕ} (xs : List (Fin n)) (z : Fin n)
    (x : Reg n) (hz : x z = false) :
    let r := phaseFreshPopulationCount k xs z
    let c := phaseBitCount k (phaseReadWires x xs)
    r.size = n+c.2 ∧ phaseReadWires (r.program.run x) r.outputs = c.1 := by
  induction k generalizing n with
  | zero =>
    refine ⟨rfl, ?_⟩
    change [x (xs.headD z)] = [(phaseReadWires x xs).headD false]
    rw [phase_read_wires_head x xs z hz]
  | succ k ih =>
    let p := phaseFreshPopulationCount k (xs.take (2^k)) z
    let rest := (xs.drop (2^k)).map p.lift
    let q := phaseFreshPopulationCount k rest (p.lift z)
    let z' := q.lift (p.lift z)
    let r := phaseFreshAdd (k+1) (p.outputs.map q.lift) q.outputs z' z'
    let u := p.program.run x
    let v := q.program.run u
    let a := phaseBitCount k ((phaseReadWires x xs).take (2^k))
    let b := phaseBitCount k ((phaseReadWires x xs).drop (2^k))
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    have hvz : v z' = false := (phase_fresh_block_lift_value q u (p.lift z)).trans huz
    obtain ⟨hp, ha⟩ := ih (xs.take (2^k)) z x hz
    obtain ⟨hq, hb⟩ := ih rest (p.lift z) u huz
    have htake : phaseReadWires x (xs.take (2^k)) = (phaseReadWires x xs).take (2^k) := by
      simp only [phaseReadWires, List.map_take]
    have hdrop : phaseReadWires u rest = (phaseReadWires x xs).drop (2^k) := by
      change phaseReadWires u ((xs.drop (2^k)).map p.lift) = _
      rw [phase_fresh_read_lift p x (xs.drop (2^k))]
      simp only [phaseReadWires, List.map_drop]
    rw [htake] at hp ha
    rw [hdrop] at hq hb
    obtain ⟨hsize, hv⟩ := phase_fresh_add_spec (k+1) (p.outputs.map q.lift) q.outputs z' z' v hvz
    have hleft : phaseReadWires v (p.outputs.map q.lift) = a.1 :=
      (phase_fresh_read_lift q u p.outputs).trans ha
    change v z' = false at hvz
    have hright : phaseReadWires v q.outputs = b.1 := hb
    change phaseReadWires (r.program.run v) r.outputs = _ at hv
    rw [hleft, hright, hvz] at hv
    refine ⟨?_, ?_⟩
    · change r.size = n+(a.2+b.2+(binomialBitAdd (k+1) a.1 b.1 false).2)
      change p.size = n+a.2 at hp
      change q.size = p.size+b.2 at hq
      change r.size = q.size+5*(k+1) at hsize
      have hledger : ∀ j (a b : List Bool) (c : Bool), (binomialBitAdd j a b c).2 = 5*j := by
        intro j xs ys c
        induction j generalizing xs ys c with
        | zero => rfl
        | succ j h =>
          simp only [binomialBitAdd, h]
          omega
      rw [hledger]
      omega
    · change phaseReadWires ((p.program.then (q.program.then r.program)).run x) r.outputs = _
      rw [phase_fresh_then_run, phase_fresh_then_run]
      exact hv

/-- The two measured populations occupy separate output words. -/
abbrev PhaseSampleCountAddresses (n : ℕ) := List (Fin n) × List (Fin n)

/-- Runs the balanced count on each of the cosine and sine blocks. -/
def phaseFreshSampleCounts {n : ℕ} (s : ℕ) (cs ss : Fin s → Fin n) (z : Fin n) :
    PhaseFreshBlock n PhaseSampleCountAddresses :=
  let p := phaseFreshPopulationCount s.size (List.ofFn cs) z
  let q := phaseFreshPopulationCount s.size ((List.ofFn ss).map p.lift) (p.lift z)
  ⟨q.size, p.program.then q.program, (p.outputs.map q.lift, q.outputs)⟩

/-- The physical counts agree with the measured Boolean record and
their total number of working wires is at most forty per sample pair. -/
theorem phase_fresh_sample_counts_spec {n s : ℕ} (cs ss : Fin s → Fin n) (z : Fin n)
    (x : Reg n) (ω : Fin (s+s) → Bool) (hz : x z = false)
    (hc : ∀ j, x (cs j) = ω (Fin.castAdd s j)) (hs : ∀ j, x (ss j) = ω (Fin.natAdd s j)) :
    let r := phaseFreshSampleCounts s cs ss z
    let y := r.program.run x
    let c := phaseSampleCountBits s ω
    r.size = n+c.2 ∧ r.size ≤ n+40*s ∧
      phaseReadWires y r.outputs.1 = c.1.1 ∧ phaseReadWires y r.outputs.2 = c.1.2 := by
  let p := phaseFreshPopulationCount s.size (List.ofFn cs) z
  let q := phaseFreshPopulationCount s.size ((List.ofFn ss).map p.lift) (p.lift z)
  let u := p.program.run x
  let v := q.program.run u
  let a := phaseBitCount s.size (List.ofFn fun j : Fin s => ω (Fin.castAdd s j))
  let b := phaseBitCount s.size (List.ofFn fun j : Fin s => ω (Fin.natAdd s j))
  have hz' : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have ha : phaseReadWires x (List.ofFn cs) = List.ofFn (fun j : Fin s => ω (Fin.castAdd s j)) := by
    simp [phaseReadWires, List.map_ofFn, Function.comp_def, hc]
  have hb : phaseReadWires u ((List.ofFn ss).map p.lift) = List.ofFn (fun j : Fin s => ω (Fin.natAdd s j)) := by
    rw [phase_fresh_read_lift p x (List.ofFn ss)]
    simp [phaseReadWires, List.map_ofFn, Function.comp_def, hs]
  obtain ⟨hpw, hpv⟩ := phase_fresh_population_count_spec s.size (List.ofFn cs) z x hz
  obtain ⟨hqw, hqv⟩ := phase_fresh_population_count_spec s.size
    ((List.ofFn ss).map p.lift) (p.lift z) u hz'
  rw [ha] at hpw hpv
  rw [hb] at hqw hqv
  change p.size = n+a.2 at hpw
  change q.size = p.size+b.2 at hqw
  have hws : q.size = n+(a.2+b.2) := by omega
  have hsamples : a.2+b.2 ≤ 40*s := (phase_sample_count_bits_spec s ω).2.2.2
  refine ⟨hws, ?_, ?_, ?_⟩
  · change q.size ≤ _
    omega
  · change phaseReadWires ((p.program.then q.program).run x) (p.outputs.map q.lift) = _
    rw [phase_fresh_then_run]
    exact (phase_fresh_read_lift q u p.outputs).trans hpv
  · change phaseReadWires ((p.program.then q.program).run x) q.outputs = _
    rw [phase_fresh_then_run]
    exact hqv

/-- The actual sample-count circuit copies both binary counts into a
separate bank ordered as cosine bits followed by sine bits. -/
noncomputable def phaseSampleCountCircuit {n : ℕ} (s : ℕ) (cs ss : Fin s → Fin n) (z : Fin n) :
    let r := phaseFreshSampleCounts s cs ss z
    Circuit (Reg (r.size+(r.outputs.1++r.outputs.2).length)) :=
  let r := phaseFreshSampleCounts s cs ss z
  phaseFreshCircuit r.program (r.outputs.1++r.outputs.2).get

/-- Including output copies, counting the measured sample pairs uses
linear Q gates and no calls to the measured unitary. -/
theorem phase_sample_count_circuit_resources {n s : ℕ} (cs ss : Fin s → Fin n) (z : Fin n)
    (x : Reg n) (ω : Fin (s+s) → Bool) (hz : x z = false)
    (hc : ∀ j, x (cs j) = ω (Fin.castAdd s j)) (hs : ∀ j, x (ss j) = ω (Fin.natAdd s j)) :
    let r := phaseFreshSampleCounts s cs ss z
    let c := phaseSampleCountCircuit s cs ss z
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      r.size+(r.outputs.1++r.outputs.2).length ≤ n+40*s+2*(s.size+1) ∧
      GateCount c ≤ 240*s+2*(s.size+1) := by
  let r := phaseFreshSampleCounts s cs ss z
  let outs := r.outputs.1++r.outputs.2
  obtain ⟨_, hw, hA, hB⟩ := phase_fresh_sample_counts_spec cs ss z x ω hz hc hs
  change r.size ≤ n+40*s at hw
  have hlength (ys : List (Fin r.size)) :
      (phaseReadWires (r.program.run x) ys).length = ys.length := List.length_map ..
  change phaseReadWires (r.program.run x) r.outputs.1 = _ at hA
  change phaseReadWires (r.program.run x) r.outputs.2 = _ at hB
  have hlenA : r.outputs.1.length = s.size+1 := by
    rw [← hlength, hA]
    exact (phase_sample_count_bits_spec s ω).2.1
  have hlenB : r.outputs.2.length = s.size+1 := by
    rw [← hlength, hB]
    exact (phase_sample_count_bits_spec s ω).2.2.1
  have hn : outs.length = 2*(s.size+1) := by
    change (r.outputs.1++r.outputs.2).length = _
    rw [List.length_append, hlenA, hlenB]
    omega
  obtain ⟨hu, hq, hg⟩ := phase_fresh_circuit_resources r.program outs.get
  refine ⟨hu, hq, ?_, ?_⟩
  · change r.size+outs.length ≤ _
    omega
  · change GateCount (phaseFreshCircuit r.program outs.get) ≤ _
    exact hg.trans (by omega)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
