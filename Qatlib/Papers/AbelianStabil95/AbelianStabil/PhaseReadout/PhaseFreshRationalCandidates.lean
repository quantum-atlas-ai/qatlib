/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshFixedCandidates
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshSampleCoordinates

@[expose] public section

/-!
# From the measured grid word to the physical candidate array

[Kitaev1995], Theorem 1. The measured numerator and the known grid
denominator first occupy equal-width registers. The fixed Euclidean
slots and all prefix candidates are then evaluated on fresh wires.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The padded denominator, measured numerator, and all candidates
live in one addressed prefix for the later window checks. -/
structure PhaseRationalRegisters (n : ℕ) where
  gridSize : List (Fin n)
  measured : List (Fin n)
  candidates : List (PhaseContinuantAddresses n)

/-- Schedules padding, fixed quotient computation, and candidate
generation without any intermediate clean-output copies. -/
def phaseFreshRationalRegisters {N : ℕ} (n : ℕ) (ys : List (Fin N)) (z one : Fin N) :
    PhaseFreshBlock N PhaseRationalRegisters :=
  let k := 2*n+2
  let fuel := 4*n+2
  let w := k*(fuel+1)
  let M := permutationPhaseGridSize n
  let p := phaseFreshMux k (phaseConstantWires M.bits z one) [] z one
  let q := phaseFreshMux k (ys.map p.lift) [] (p.lift z) (p.lift one)
  let Z := q.lift (p.lift z)
  let O := q.lift (p.lift one)
  let e := phaseFreshEuclidDigits k fuel (p.outputs.map q.lift) q.outputs Z O
  let r := phaseFreshFixedCandidates w (e.lift Z) (e.lift O) e.outputs
  ⟨r.size, p.program.then (q.program.then (e.program.then r.program)),
    ⟨((p.outputs.map q.lift).map e.lift).map r.lift, (q.outputs.map e.lift).map r.lift, r.outputs⟩⟩

/-- The candidate-only view of the addressed rational prefix. -/
def phaseFreshRationalCandidates {N : ℕ} (n : ℕ) (ys : List (Fin N)) (z one : Fin N) :
    PhaseFreshBlock N (fun m => List (PhaseContinuantAddresses m)) :=
  let p := phaseFreshRationalRegisters n ys z one
  ⟨p.size, p.program, p.outputs.candidates⟩

set_option maxHeartbeats 700000 in
/-- Every candidate wire pair matches the fixed Boolean decoder's array.
The assigned widths equal the sum of the padding, Euclidean, and
prefix ledgers. -/
theorem phase_fresh_rational_registers_spec {N : ℕ} (n : ℕ) (ys : List (Fin N)) (z one : Fin N)
    (x : Reg N) (hz : x z = false) (hone : x one = true) :
    let k := 2*n+2
    let fuel := 4*n+2
    let w := k*(fuel+1)
    let M := permutationPhaseGridSize n
    let a := phaseBitMux true k M.bits []
    let b := phaseBitMux true k (phaseReadWires x ys) []
    let e := phaseFixedDigits k fuel a b
    let c := phaseFixedCandidates w e.1
    let p := phaseFreshRationalRegisters n ys z one
    let u := p.program.run x
    p.size = N+6*k+fuel*(14*k^2+18*k)+c.2 ∧
      phaseReadWires u p.outputs.gridSize = a ∧ phaseReadWires u p.outputs.measured = b ∧
      p.outputs.candidates.map (phaseReadCandidate u) = c.1 := by
  let k := 2*n+2
  let fuel := 4*n+2
  let w := k*(fuel+1)
  let M := permutationPhaseGridSize n
  let constant := phaseConstantWires M.bits z one
  let p := phaseFreshMux k constant [] z one
  let u := p.program.run x
  let q := phaseFreshMux k (ys.map p.lift) [] (p.lift z) (p.lift one)
  let v := q.program.run u
  let Z := q.lift (p.lift z)
  let O := q.lift (p.lift one)
  let A := p.outputs.map q.lift
  let B := q.outputs
  let e := phaseFreshEuclidDigits k fuel A B Z O
  let t := e.program.run v
  let r := phaseFreshFixedCandidates w (e.lift Z) (e.lift O) e.outputs
  let a := phaseBitMux true k M.bits []
  let b := phaseBitMux true k (phaseReadWires x ys) []
  let E := phaseFixedDigits k fuel a b
  let C := phaseFixedCandidates w E.1
  have hconst : phaseReadWires x constant = M.bits := phase_constant_wires_read M.bits z one x hz hone
  have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
  have hvz : v Z = false := (phase_fresh_block_lift_value q u _).trans huz
  have hvo : v O = true := (phase_fresh_block_lift_value q u _).trans huo
  have htz : t (e.lift Z) = false := (phase_fresh_block_lift_value e v _).trans hvz
  have hto : t (e.lift O) = true := (phase_fresh_block_lift_value e v _).trans hvo
  obtain ⟨hp, hpa⟩ := phase_fresh_mux_spec k constant [] z one x hz
  change p.size = N+3*k at hp
  change phaseReadWires u p.outputs = phaseBitMux (x one) k (phaseReadWires x constant) [] at hpa
  rw [hone, hconst] at hpa
  obtain ⟨hq, hqb⟩ := phase_fresh_mux_spec k (ys.map p.lift) [] (p.lift z) (p.lift one) u huz
  change q.size = p.size+3*k at hq
  change phaseReadWires v B = phaseBitMux (u (p.lift one)) k (phaseReadWires u (ys.map p.lift)) [] at hqb
  rw [huo, phase_fresh_read_lift] at hqb
  have hva : phaseReadWires v A = a := (phase_fresh_read_lift q u p.outputs).trans hpa
  have hwA : A.length = k := by
    have h := congrArg List.length hva
    simpa only [phaseReadWires, List.length_map, a, phase_bit_mux_length] using h
  have hwB : B.length = k := by
    have h := congrArg List.length hqb
    simpa only [phaseReadWires, List.length_map, phase_bit_mux_length] using h
  obtain ⟨he, hslots⟩ := phase_fresh_euclid_digits_spec k fuel A B Z O v hvz hvo hwA hwB
  change e.size = q.size+fuel*(14*k^2+18*k) at he
  change e.outputs.map (phaseReadEuclidDigit t) =
    (phaseFixedDigits k fuel (phaseReadWires v A) (phaseReadWires v B)).1 at hslots
  rw [hva, hqb] at hslots
  obtain ⟨hr, hc⟩ := phase_fresh_fixed_candidates_spec w (e.lift Z) (e.lift O) e.outputs t htz hto
  change r.size = e.size+(phaseFixedCandidates w (e.outputs.map (phaseReadEuclidDigit t))).2 at hr
  change r.outputs.map (phaseReadCandidate (r.program.run t)) =
    (phaseFixedCandidates w (e.outputs.map (phaseReadEuclidDigit t))).1 at hc
  rw [hslots] at hr hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · change r.size = N+6*k+fuel*(14*k^2+18*k)+C.2
    change r.size = e.size+C.2 at hr
    omega
  · change phaseReadWires ((p.program.then (q.program.then (e.program.then r.program))).run x)
      ((A.map e.lift).map r.lift) = a
    rw [phase_fresh_then_run, phase_fresh_then_run, phase_fresh_then_run]
    exact (phase_fresh_read_lift r t (A.map e.lift)).trans ((phase_fresh_read_lift e v A).trans hva)
  · change phaseReadWires ((p.program.then (q.program.then (e.program.then r.program))).run x)
      ((B.map e.lift).map r.lift) = b
    rw [phase_fresh_then_run, phase_fresh_then_run, phase_fresh_then_run]
    exact (phase_fresh_read_lift r t (B.map e.lift)).trans ((phase_fresh_read_lift e v B).trans hqb)
  · change r.outputs.map (phaseReadCandidate ((p.program.then (q.program.then (e.program.then r.program))).run x)) = C.1
    rw [phase_fresh_then_run, phase_fresh_then_run, phase_fresh_then_run]
    exact hc

/-- The candidate-only proof also records all padding, Euclidean, and
prefix work. -/
theorem phase_fresh_rational_candidates_spec {N : ℕ} (n : ℕ) (ys : List (Fin N)) (z one : Fin N)
    (x : Reg N) (hz : x z = false) (hone : x one = true) :
    let k := 2*n+2
    let fuel := 4*n+2
    let w := k*(fuel+1)
    let M := permutationPhaseGridSize n
    let a := phaseBitMux true k M.bits []
    let b := phaseBitMux true k (phaseReadWires x ys) []
    let e := phaseFixedDigits k fuel a b
    let c := phaseFixedCandidates w e.1
    let p := phaseFreshRationalCandidates n ys z one
    p.size = N+6*k+fuel*(14*k^2+18*k)+c.2 ∧
      p.outputs.map (phaseReadCandidate (p.program.run x)) = c.1 := by
  obtain ⟨hwork, _, _, hvalues⟩ := phase_fresh_rational_registers_spec n ys z one x hz hone
  exact ⟨hwork, hvalues⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
