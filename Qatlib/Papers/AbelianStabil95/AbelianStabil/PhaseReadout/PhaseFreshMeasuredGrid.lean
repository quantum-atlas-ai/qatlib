/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshSampleOctant
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshDyadicLift
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Actual wide-register grid assembly from the multiscale record

[Kitaev1995], Lemma 10 and Theorem 1. Each scale's raw Boolean samples
directly supply the octant arithmetic. The canonical dyadic lifts
retain the numerator bits and append only the next high bit.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Addresses of the numerator and the three wires retained by the next
dyadic lift. -/
structure PhaseGridAddresses (n : ℕ) where
  bits : List (Fin n)
  leadingLow : Fin n
  leadingHigh : Fin n
  lowerNonzero : Fin n

/-- An addressed classifier consumes the two sample blocks at a single scale. -/
abbrev PhaseScaleBuilder (s : ℕ) :=
  ∀ {n : ℕ}, (Fin s → Fin n) → (Fin s → Fin n) → Fin n → Fin n →
    PhaseFreshBlock n (fun m => Fin 3 → Fin m)

/-- Reads the sample registers from high to low scales and performs the
same dyadic recursion as the classical phase reconstruction. -/
def phaseFreshGridFrom {s : ℕ} (build : PhaseScaleBuilder s) : (depth : ℕ) → {n : ℕ} →
    (Fin (depth+1) → Fin s → Fin n) → (Fin (depth+1) → Fin s → Fin n) → Fin n → Fin n →
    PhaseFreshBlock n PhaseGridAddresses
  | 0, _, cs, ss, z, one =>
    let p := build (cs 0) (ss 0) z one
    ⟨p.size, p.program, ⟨[p.outputs 0, p.outputs 1, p.outputs 2], p.outputs 1, p.outputs 2, p.outputs 0⟩⟩
  | d+1, _, cs, ss, z, one =>
    let p := phaseFreshGridFrom build d (fun j => cs j.succ) (fun j => ss j.succ) z one
    let q := build (fun j => p.lift (cs 0 j)) (fun j => p.lift (ss 0 j))
      (p.lift z) (p.lift one)
    let r := phaseFreshDyadicLift q.outputs (q.lift p.outputs.leadingLow) (q.lift p.outputs.leadingHigh)
      (q.lift p.outputs.lowerNonzero)
    let old := (p.outputs.bits.map q.lift).map r.lift
    ⟨r.size, p.program.then (q.program.then r.program),
      ⟨old++[r.outputs.1], r.lift (q.lift p.outputs.leadingHigh), r.outputs.1, r.outputs.2⟩⟩

/-- Instantiates every scale with the addressed measured-octant classifier. -/
def phaseFreshMeasuredGrid (s depth : ℕ) {n : ℕ}
    (cs ss : Fin (depth+1) → Fin s → Fin n) (z one : Fin n) :
    PhaseFreshBlock n PhaseGridAddresses :=
  phaseFreshGridFrom (fun {_} => phaseFreshSampleOctant s) depth cs ss z one

/-- The sample-to-octant program has at most 853 fresh work wires per
sample pair before reserving a separate output bank. -/
private theorem phase_fresh_octant_work {n s : ℕ} (cs ss : Fin s → Fin n) (z one : Fin n)
    (x : Reg n) (ω : Fin (s+s) → Bool) (hz : x z = false) (hone : x one = true) (hpos : 0 < s)
    (hc : ∀ j, x (cs j) = ω (Fin.castAdd s j)) (hs : ∀ j, x (ss j) = ω (Fin.natAdd s j)) :
    (phaseFreshSampleOctant s cs ss z one).size ≤ n+853*s := by
  have hw := (phase_fresh_sample_octant_spec cs ss z one x ω hz hone hc hs).1
  have ⟨ha, hb⟩ := phase_sample_width_bounds hpos
  omega

set_option maxHeartbeats 650000 in
/-- The assigned wires contain exactly the previously verified pure
grid numerator and summary bits. The running space bound charges one
classifier at each scale and twelve assignments at each dyadic lift. -/
private theorem phase_fresh_grid_from_spec {s : ℕ} (build : PhaseScaleBuilder s)
    (hBuild : ∀ {n : ℕ} (cs ss : Fin s → Fin n) (z one : Fin n) (x : Reg n)
      (ω : Fin (s+s) → Bool), x z = false → x one = true →
      (∀ j, x (cs j) = ω (Fin.castAdd s j)) → (∀ j, x (ss j) = ω (Fin.natAdd s j)) →
      let q := build cs ss z one
      q.size ≤ n+853*s ∧
        ∀ j : Fin 3, q.program.run x (q.outputs j) = (phaseSampleOctant s ω).val.testBit j.val)
    (depth : ℕ) {n : ℕ}
    (cs ss : Fin (depth+1) → Fin s → Fin n) (z one : Fin n) (x : Reg n)
    (ω : Fin (depth+1) → Fin (s+s) → Bool) (hz : x z = false) (hone : x one = true)
    (hc : ∀ i j, x (cs i j) = ω i (Fin.castAdd s j)) (hs : ∀ i j, x (ss i j) = ω i (Fin.natAdd s j)) :
    let p := phaseFreshGridFrom build depth cs ss z one
    let w := phaseDyadicBitAssembly depth (fun j => phaseSampleOctant s (ω j))
    let y := p.program.run x
    p.size ≤ n+(853*s)*(depth+1)+12*depth ∧ phaseReadWires y p.outputs.bits = w.bits ∧
      y p.outputs.leadingLow = w.leadingLow ∧ y p.outputs.leadingHigh = w.leadingHigh ∧
      y p.outputs.lowerNonzero = w.lowerNonzero := by
  induction depth generalizing n with
  | zero =>
    simp only [phaseFreshGridFrom, phaseDyadicBitAssembly, zero_add, mul_one, mul_zero, add_zero]
    let p := build (cs 0) (ss 0) z one
    let y := p.program.run x
    let b := phaseOctantControls (phaseSampleOctant s (ω 0))
    obtain ⟨hp, h⟩ := hBuild (cs 0) (ss 0) z one x (ω 0) hz hone (hc 0) (hs 0)
    have h₀ : y (p.outputs 0) = b.1 := h 0
    have h₁ : y (p.outputs 1) = b.2.1 := h 1
    have h₂ : y (p.outputs 2) = b.2.2 := h 2
    change p.size ≤ n+853*s ∧
      [y (p.outputs 0), y (p.outputs 1), y (p.outputs 2)] = [b.1, b.2.1, b.2.2] ∧
      y (p.outputs 1) = b.2.1 ∧ y (p.outputs 2) = b.2.2 ∧ y (p.outputs 0) = b.1
    exact ⟨hp, by rw [h₀, h₁, h₂], h₁, h₂, h₀⟩
  | succ d ih =>
    simp only [phaseFreshGridFrom, phaseDyadicBitAssembly]
    let p := phaseFreshGridFrom build d (fun j => cs j.succ) (fun j => ss j.succ) z one
    let u := p.program.run x
    let t := phaseDyadicBitAssembly d (fun j => phaseSampleOctant s (ω j.succ))
    let C := fun j : Fin s => p.lift (cs 0 j)
    let S := fun j : Fin s => p.lift (ss 0 j)
    let q := build C S (p.lift z) (p.lift one)
    let v := q.program.run u
    let r := phaseFreshDyadicLift q.outputs (q.lift p.outputs.leadingLow) (q.lift p.outputs.leadingHigh)
      (q.lift p.outputs.lowerNonzero)
    let y := r.program.run v
    let b := phaseOctantControls (phaseSampleOctant s (ω 0))
    let h := phaseDyadicHighBit b.1 b.2.1 b.2.2 t.leadingLow t.leadingHigh t.lowerNonzero
    obtain ⟨hp, hbits, hlow, hhigh, hnz⟩ :=
      ih (fun j => cs j.succ) (fun j => ss j.succ) z one x (fun j => ω j.succ) hz hone
        (fun i => hc i.succ) (fun i => hs i.succ)
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
    have hc' (j : Fin s) : u (C j) = ω 0 (Fin.castAdd s j) :=
      (phase_fresh_block_lift_value p x (cs 0 j)).trans (hc 0 j)
    have hs' (j : Fin s) : u (S j) = ω 0 (Fin.natAdd s j) :=
      (phase_fresh_block_lift_value p x (ss 0 j)).trans (hs 0 j)
    obtain ⟨hq, hlabel⟩ := hBuild C S (p.lift z) (p.lift one) u (ω 0) huz huo hc' hs'
    have h₀ : v (q.outputs 0) = b.1 := hlabel 0
    have h₁ : v (q.outputs 1) = b.2.1 := hlabel 1
    have h₂ : v (q.outputs 2) = b.2.2 := hlabel 2
    have hl : v (q.lift p.outputs.leadingLow) = t.leadingLow :=
      (phase_fresh_block_lift_value q u _).trans hlow
    have hh : v (q.lift p.outputs.leadingHigh) = t.leadingHigh :=
      (phase_fresh_block_lift_value q u _).trans hhigh
    have hn : v (q.lift p.outputs.lowerNonzero) = t.lowerNonzero :=
      (phase_fresh_block_lift_value q u _).trans hnz
    obtain ⟨hr, hhi, hflag⟩ := phase_fresh_dyadic_lift_eval q.outputs (q.lift p.outputs.leadingLow)
      (q.lift p.outputs.leadingHigh) (q.lift p.outputs.lowerNonzero) v
    change y r.outputs.1 = _ at hhi
    change y r.outputs.2 = _ at hflag
    rw [h₀, h₁, h₂, hl, hh, hn] at hhi
    rw [hl, hn] at hflag
    have hrun : (p.program.then (q.program.then r.program)).run x = y := by
      rw [phase_fresh_then_run, phase_fresh_then_run]
    change r.size ≤ n+(853*s)*(d+1+1)+12*(d+1) ∧
      phaseReadWires ((p.program.then (q.program.then r.program)).run x)
        (((p.outputs.bits.map q.lift).map r.lift)++[r.outputs.1]) = t.bits++[h] ∧
      (p.program.then (q.program.then r.program)).run x (r.lift (q.lift p.outputs.leadingHigh)) = t.leadingHigh ∧
      (p.program.then (q.program.then r.program)).run x r.outputs.1 = h ∧
      (p.program.then (q.program.then r.program)).run x r.outputs.2 = (t.leadingLow || t.lowerNonzero)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change p.size ≤ n+(853*s)*(d+1)+12*d at hp
      change q.size ≤ p.size+853*s at hq
      change r.size = q.size+12 at hr
      rw [Nat.mul_add (853*s) (d+1) 1, Nat.mul_one]
      omega
    · rw [hrun]
      have hprev : phaseReadWires y ((p.outputs.bits.map q.lift).map r.lift) = t.bits :=
        (phase_fresh_read_lift r v (p.outputs.bits.map q.lift)).trans
          ((phase_fresh_read_lift q u p.outputs.bits).trans hbits)
      change List.map y (((p.outputs.bits.map q.lift).map r.lift)++[r.outputs.1]) = _
      rw [List.map_append]
      change phaseReadWires y ((p.outputs.bits.map q.lift).map r.lift)++[y r.outputs.1] = _
      rw [hprev, hhi]
    · rw [hrun]
      exact (phase_fresh_block_lift_value r v _).trans hh
    · rw [hrun]
      exact hhi
    · rw [hrun]
      exact hflag

/-- The physical grid consumes the raw sample record and realizes the
canonical numerator and summary using the linear bound for each scale. -/
theorem phase_fresh_measured_grid_spec (depth : ℕ) {n s : ℕ}
    (cs ss : Fin (depth+1) → Fin s → Fin n) (z one : Fin n) (x : Reg n)
    (ω : Fin (depth+1) → Fin (s+s) → Bool) (hz : x z = false) (hone : x one = true) (hpos : 0 < s)
    (hc : ∀ i j, x (cs i j) = ω i (Fin.castAdd s j)) (hs : ∀ i j, x (ss i j) = ω i (Fin.natAdd s j)) :
    let p := phaseFreshMeasuredGrid s depth cs ss z one
    let w := phaseDyadicBitAssembly depth (fun j => phaseSampleOctant s (ω j))
    let y := p.program.run x
    p.size ≤ n+(853*s)*(depth+1)+12*depth ∧ phaseReadWires y p.outputs.bits = w.bits ∧
      y p.outputs.leadingLow = w.leadingLow ∧ y p.outputs.leadingHigh = w.leadingHigh ∧
      y p.outputs.lowerNonzero = w.lowerNonzero := by
  apply phase_fresh_grid_from_spec (fun {_} => phaseFreshSampleOctant s) ?_ depth cs ss z one x ω hz hone hc hs
  intro a C S Z O v record hz' hone' hc' hs'
  exact ⟨phase_fresh_octant_work C S Z O v record hz' hone' hpos hc' hs',
    (phase_fresh_sample_octant_spec C S Z O v record hz' hone' hc' hs').2⟩

/-- The actual Q grid circuit with the little-endian numerator copied
to a contiguous bank. -/
noncomputable def phaseMeasuredGridCircuit (depth : ℕ) {n s : ℕ}
    (cs ss : Fin (depth+1) → Fin s → Fin n) (z one : Fin n) :
    let p := phaseFreshMeasuredGrid s depth cs ss z one
    Circuit (Reg (p.size+p.outputs.bits.length)) :=
  let p := phaseFreshMeasuredGrid s depth cs ss z one
  phaseFreshCircuit p.program p.outputs.bits.get

/-- The physical postprocessing from all samples to the canonical grid
numerator has linear gate and work bounds in the number of samples
times the number of scales. It adds no calls to the source oracle. -/
theorem phase_measured_grid_circuit_resources (depth : ℕ) {n s : ℕ}
    (cs ss : Fin (depth+1) → Fin s → Fin n) (z one : Fin n) (x : Reg n)
    (ω : Fin (depth+1) → Fin (s+s) → Bool) (hz : x z = false) (hone : x one = true) (hpos : 0 < s)
    (hc : ∀ i j, x (cs i j) = ω i (Fin.castAdd s j)) (hs : ∀ i j, x (ss i j) = ω i (Fin.natAdd s j)) :
    let p := phaseFreshMeasuredGrid s depth cs ss z one
    let c := phaseMeasuredGridCircuit depth cs ss z one
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      p.size+p.outputs.bits.length ≤ n+853*s*(depth+1)+13*depth+3 ∧
      GateCount c ≤ 5118*s*(depth+1)+73*depth+3 := by
  let p := phaseFreshMeasuredGrid s depth cs ss z one
  let f := fun j => phaseSampleOctant s (ω j)
  obtain ⟨hw, hb, _, _, _⟩ := phase_fresh_measured_grid_spec depth cs ss z one x ω hz hone hpos hc hs
  change p.size ≤ n+853*s*(depth+1)+12*depth at hw
  change phaseReadWires (p.program.run x) p.outputs.bits = (phaseDyadicBitAssembly depth f).bits at hb
  have hl := congrArg List.length hb
  have hlen : p.outputs.bits.length = depth+3 := by
    change (p.outputs.bits.map (p.program.run x)).length = _ at hl
    rw [List.length_map, (phase_dyadic_bit_assembly_spec depth f).2.1] at hl
    exact hl
  obtain ⟨hu, hquery, hg⟩ := phase_fresh_circuit_resources p.program p.outputs.bits.get
  refine ⟨hu, hquery, ?_, ?_⟩
  · change p.size+p.outputs.bits.length ≤ _
    omega
  · calc
      GateCount (phaseMeasuredGridCircuit depth cs ss z one) ≤ 6*(p.size-n)+p.outputs.bits.length := hg
      _ ≤ 6*(853*s*(depth+1)+12*depth)+(depth+3) := by omega
      _ = 5118*s*(depth+1)+73*depth+3 := by ring

/-- On a basis record, the clean grid circuit copies exactly the
canonical numerator bits, while restoring the entire prefix. -/
theorem phase_measured_grid_circuit_on_ket (depth : ℕ) {n s : ℕ}
    (cs ss : Fin (depth+1) → Fin s → Fin n) (z one : Fin n)
    (ω : Fin (depth+1) → Fin (s+s) → Bool) (hpos : 0 < s) :
    let p := phaseFreshMeasuredGrid s depth cs ss z one
    let d := p.outputs.bits.length
    ∀ v : Reg (p.size+d),
      let x : Reg n := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size d)))
      x z = false → x one = true →
      (∀ i j, x (cs i j) = ω i (Fin.castAdd s j)) → (∀ i j, x (ss i j) = ω i (Fin.natAdd s j)) →
      (∀ j : Fin d, v (Fin.natAdd p.size j) = false) →
      (∀ i : Fin (p.size+d), n ≤ i.val → i.val < p.size → v i = false) →
      ∃ y : Reg (p.size+d),
        Run (1 : Matrix (Reg (p.size+d)) (Reg (p.size+d)) ℂ)
          (phaseMeasuredGridCircuit depth cs ss z one) (Ket v) = Ket y ∧
        (∀ i, i.val < p.size → y i = v i) ∧
        (List.ofFn (fun j : Fin d => y (Fin.natAdd p.size j))) =
          (phaseDyadicBitAssembly depth (fun j => phaseSampleOctant s (ω j))).bits := by
  intro p d v x hz hone hc hs hresult hwork
  obtain ⟨hrun, hkeep, hout⟩ := phase_fresh_circuit_on_ket p.program p.outputs.bits.get v hwork
  obtain ⟨_, hb, _, _, _⟩ := phase_fresh_measured_grid_spec depth cs ss z one x ω hz hone hpos hc hs
  refine ⟨_, hrun, hkeep, ?_⟩
  calc
    _ = List.ofFn (fun j : Fin d => p.program.run x (p.outputs.bits.get j)) := by
      apply congrArg List.ofFn
      funext j
      rw [hout j, hresult j, Bool.false_xor]
    _ = phaseReadWires (p.program.run x) p.outputs.bits :=
      List.ofFn_getElem_eq_map p.outputs.bits (p.program.run x)
    _ = _ := hb

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
