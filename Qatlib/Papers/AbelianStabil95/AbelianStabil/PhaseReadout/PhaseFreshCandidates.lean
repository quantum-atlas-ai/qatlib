/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshContinuant
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshEuclid
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedCandidates

@[expose] public section

/-!
# Physical registers for fixed continued-fraction candidates

[Kitaev1995], Theorem 1. Each scheduled prefix uses the addressed
continuant and two multiplexers. An inactive prefix supplies the
fixed zero fraction and reserves the same output positions.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- One scheduled prefix and the wire controlling its inclusion. -/
structure PhasePrefixInput (n : ℕ) where
  active : Fin n
  digits : List (List (Fin n))

/-- The addressed candidate is the swapped continuant passed through
the same two fixed-width mask muxes as the Boolean decoder. -/
def phaseFreshCandidate {n : ℕ} (w : ℕ) (z one : Fin n) (c : PhasePrefixInput n) :
    PhaseFreshBlock n PhaseContinuantAddresses :=
  let p := phaseFreshContinuant w z one c.digits
  let q := phaseFreshMux w p.outputs.2 [] (p.lift z) (p.lift c.active)
  let r := phaseFreshMux w (p.outputs.1.map q.lift) [q.lift (p.lift one)]
    (q.lift (p.lift z)) (q.lift (p.lift c.active))
  ⟨r.size, p.program.then (q.program.then r.program), (q.outputs.map r.lift, r.outputs)⟩

/-- Reading an addressed pair gives its two little-endian words. -/
def phaseReadCandidate {n : ℕ} (x : Reg n) (c : PhaseContinuantAddresses n) : List Bool × List Bool :=
  (phaseReadWires x c.1, phaseReadWires x c.2)

/-- The addressed candidate supplies the exact Boolean words, with one
work wire per continuant assignment and six per masked column. -/
theorem phase_fresh_candidate_spec {n : ℕ} (w : ℕ) (z one : Fin n) (c : PhasePrefixInput n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshCandidate w z one c
    let t := bitContinuant w (c.digits.map (phaseReadWires x))
    p.size = n+t.2+6*w ∧ phaseReadCandidate (p.program.run x) p.outputs =
      phaseMaskCandidate w (x c.active) t.1.swap := by
  let p := phaseFreshContinuant w z one c.digits
  let u := p.program.run x
  let q := phaseFreshMux w p.outputs.2 [] (p.lift z) (p.lift c.active)
  let v := q.program.run u
  let r := phaseFreshMux w (p.outputs.1.map q.lift) [q.lift (p.lift one)]
    (q.lift (p.lift z)) (q.lift (p.lift c.active))
  let y := r.program.run v
  let t := bitContinuant w (c.digits.map (phaseReadWires x))
  obtain ⟨hp, h₁, h₂⟩ := phase_fresh_continuant_spec w z one c.digits x hz hone
  change p.size = n+t.2 at hp
  change phaseReadWires u p.outputs.1 = t.1.1 at h₁
  change phaseReadWires u p.outputs.2 = t.1.2 at h₂
  have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have hvz : v (q.lift (p.lift z)) = false := (phase_fresh_block_lift_value q u _).trans huz
  have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
  have hvo : v (q.lift (p.lift one)) = true := (phase_fresh_block_lift_value q u _).trans huo
  have hua : u (p.lift c.active) = x c.active := phase_fresh_block_lift_value p x _
  have hva : v (q.lift (p.lift c.active)) = x c.active := (phase_fresh_block_lift_value q u _).trans hua
  obtain ⟨hq, hN⟩ := phase_fresh_mux_spec w p.outputs.2 [] (p.lift z) (p.lift c.active) u huz
  change q.size = p.size+3*w at hq
  change phaseReadWires v q.outputs = phaseBitMux (u (p.lift c.active)) w (phaseReadWires u p.outputs.2) [] at hN
  rw [hua, h₂] at hN
  obtain ⟨hr, hD⟩ := phase_fresh_mux_spec w (p.outputs.1.map q.lift) [q.lift (p.lift one)]
    (q.lift (p.lift z)) (q.lift (p.lift c.active)) v hvz
  change r.size = q.size+3*w at hr
  change phaseReadWires y r.outputs = phaseBitMux (v (q.lift (p.lift c.active))) w
    (phaseReadWires v (p.outputs.1.map q.lift)) [v (q.lift (p.lift one))] at hD
  have hlift : phaseReadWires v (p.outputs.1.map q.lift) = t.1.1 :=
    (phase_fresh_read_lift q u p.outputs.1).trans h₁
  rw [hva, hlift, hvo] at hD
  constructor
  · change r.size = n+t.2+6*w
    omega
  · change phaseReadCandidate ((p.program.then (q.program.then r.program)).run x)
      (q.outputs.map r.lift, r.outputs) = _
    rw [phase_fresh_then_run, phase_fresh_then_run]
    exact Prod.ext ((phase_fresh_read_lift r v q.outputs).trans hN) hD

/-- Evaluates and masks all scheduled prefixes, with a disjoint range of
fresh addresses for every candidate. -/
def phaseFreshCandidateList (w : ℕ) : (fuel : ℕ) → {n : ℕ} → Fin n → Fin n → List (PhasePrefixInput n) →
    PhaseFreshBlock n (fun m => List (PhaseContinuantAddresses m))
  | 0, n, _, _, _ => ⟨n, .empty n, []⟩
  | _+1, n, _, _, [] => ⟨n, .empty n, []⟩
  | fuel+1, _, z, one, c :: cs =>
    let p := phaseFreshCandidate w z one c
    let t := phaseFreshCandidateList w fuel (p.lift z) (p.lift one)
      (cs.map fun r => ⟨p.lift r.active, r.digits.map (List.map p.lift)⟩)
    ⟨t.size, p.program.then t.program,
      (p.outputs.1.map t.lift, p.outputs.2.map t.lift) :: t.outputs⟩

/-- The bit program's value for one schedule entry. -/
def phaseDecodePrefixInput {n : ℕ} (w : ℕ) (x : Reg n) (c : PhasePrefixInput n) : List Bool × List Bool :=
  phaseMaskCandidate w (x c.active) (bitContinuant w (c.digits.map (phaseReadWires x))).1.swap

/-- The continuant and two masks account for all work at a schedule entry. -/
def phasePrefixInputWork {n : ℕ} (w : ℕ) (x : Reg n) (c : PhasePrefixInput n) : ℕ :=
  (bitContinuant w (c.digits.map (phaseReadWires x))).2+6*w

set_option maxHeartbeats 600000 in
/-- The addressed candidate array repeats the fixed Boolean schedule
and uses exactly the corresponding sum of work counters. -/
theorem phase_fresh_candidate_list_spec {n : ℕ} (w fuel : ℕ) (z one : Fin n)
    (cs : List (PhasePrefixInput n)) (x : Reg n) (hz : x z = false) (hone : x one = true)
    (hfit : cs.length ≤ fuel) :
    let p := phaseFreshCandidateList w fuel z one cs
    p.size = n+(cs.map (phasePrefixInputWork w x)).sum ∧
      p.outputs.map (phaseReadCandidate (p.program.run x)) = cs.map (phaseDecodePrefixInput w x) := by
  induction fuel generalizing n with
  | zero =>
    have hn : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst cs
    exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    cases cs with
    | nil => exact ⟨rfl, rfl⟩
    | cons c cs =>
      let p := phaseFreshCandidate w z one c
      let u := p.program.run x
      let lift := fun r : PhasePrefixInput n =>
        (⟨p.lift r.active, r.digits.map (List.map p.lift)⟩ : PhasePrefixInput p.size)
      let t := phaseFreshCandidateList w fuel (p.lift z) (p.lift one) (cs.map lift)
      let v := t.program.run u
      have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
      have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
      obtain ⟨hp, hc⟩ := phase_fresh_candidate_spec w z one c x hz hone
      have hp' : p.size = n+phasePrefixInputWork w x c := by
        simpa only [phasePrefixInputWork, ← Nat.add_assoc] using hp
      change phaseReadCandidate u p.outputs = phaseDecodePrefixInput w x c at hc
      have htail : (cs.map lift).length ≤ fuel := by
        rw [List.length_map]
        simpa only [List.length_cons, Nat.succ_le_succ_iff] using hfit
      obtain ⟨ht, hcs⟩ := ih (p.lift z) (p.lift one) (cs.map lift) u huz huo htail
      have hbits (r : PhasePrefixInput n) :
          (lift r).digits.map (phaseReadWires u) = r.digits.map (phaseReadWires x) := by
        change (r.digits.map (List.map p.lift)).map (phaseReadWires u) = _
        rw [List.map_map]
        apply List.map_congr_left
        intro d _
        exact phase_fresh_read_lift p x d
      have hw : (cs.map lift).map (phasePrefixInputWork w u) = cs.map (phasePrefixInputWork w x) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a _
        change (bitContinuant w ((lift a).digits.map (phaseReadWires u))).2+6*w = _
        rw [hbits a]
        rfl
      have hval : (cs.map lift).map (phaseDecodePrefixInput w u) = cs.map (phaseDecodePrefixInput w x) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a _
        change phaseMaskCandidate w (u (p.lift a.active))
          (bitContinuant w ((lift a).digits.map (phaseReadWires u))).1.swap = _
        have ha : u (p.lift a.active) = x a.active := phase_fresh_block_lift_value p x _
        rw [ha, hbits a]
        rfl
      change t.size = p.size+((cs.map lift).map (phasePrefixInputWork w u)).sum at ht
      change t.outputs.map (phaseReadCandidate v) = (cs.map lift).map (phaseDecodePrefixInput w u) at hcs
      rw [hw] at ht
      rw [hval] at hcs
      constructor
      · change t.size = n+((c :: cs).map (phasePrefixInputWork w x)).sum
        rw [List.map_cons, List.sum_cons]
        omega
      · change ((p.outputs.1.map t.lift, p.outputs.2.map t.lift) :: t.outputs).map
          (phaseReadCandidate ((p.program.then t.program).run x)) = _
        rw [phase_fresh_then_run]
        change phaseReadCandidate v (p.outputs.1.map t.lift, p.outputs.2.map t.lift) ::
          t.outputs.map (phaseReadCandidate v) = _
        have hu : phaseReadCandidate v (p.outputs.1.map t.lift, p.outputs.2.map t.lift) =
            phaseReadCandidate u p.outputs :=
          Prod.ext (phase_fresh_read_lift t u p.outputs.1) (phase_fresh_read_lift t u p.outputs.2)
        rw [hu, hc, hcs]
        rfl

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
