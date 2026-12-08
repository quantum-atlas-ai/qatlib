/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshRipple
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateBits

@[expose] public section

/-!
# Padded comparisons and their addressed conjunction

[Kitaev1995], Theorem 1. The phase test compares unsigned words at
their common width. The starting carry distinguishes the strict and
non-strict cases, and an AND wire combines each additional check.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The two compared wire words and the choice of strictness. -/
structure PhaseCompareInput (n : ℕ) where
  strict : Bool
  leftWord : List (Fin n)
  rightWord : List (Fin n)

/-- Gives the original Boolean comparator and its work count. -/
def phaseReadComparison {n : ℕ} (x : Reg n) (c : PhaseCompareInput n) : Bool × ℕ :=
  let a := phaseReadWires x c.leftWord
  let b := phaseReadWires x c.rightWord
  binomialBitCompare (max a.length b.length) a b (!c.strict)

/-- Moves a comparison to the same live words in a larger prefix. -/
def PhaseCompareInput.lift {n : ℕ} {F : ℕ → Type} (c : PhaseCompareInput n) (p : PhaseFreshBlock n F) :
    PhaseCompareInput p.size :=
  ⟨c.strict, c.leftWord.map p.lift, c.rightWord.map p.lift⟩

/-- Lifting a comparison leaves its result and counted width unchanged. -/
theorem phase_read_comparison_lift {n : ℕ} {F : ℕ → Type} (c : PhaseCompareInput n) (p : PhaseFreshBlock n F)
    (x : Reg n) : phaseReadComparison (p.program.run x) (c.lift p) = phaseReadComparison x c := by
  simp only [phaseReadComparison, PhaseCompareInput.lift, phase_fresh_read_lift]

/-- Implements the padded comparison at fresh addresses. -/
def phaseFreshCompareWords {n : ℕ} (c : PhaseCompareInput n) (z one : Fin n) :
    PhaseFreshBlock n Fin :=
  phaseFreshCompare (max c.leftWord.length c.rightWord.length) c.leftWord c.rightWord z
    (if c.strict then z else one)

/-- Its physical allocations and comparison bit are exactly those of
the existing counted Boolean comparator. -/
theorem phase_fresh_compare_words_spec {n : ℕ} (c : PhaseCompareInput n) (z one : Fin n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshCompareWords c z one
    p.size = n+(phaseReadComparison x c).2 ∧ p.program.run x p.outputs = (phaseReadComparison x c).1 := by
  let A := phaseReadWires x c.leftWord
  let B := phaseReadWires x c.rightWord
  let k := max c.leftWord.length c.rightWord.length
  let p := phaseFreshCompareWords c z one
  let init := if c.strict then z else one
  have hA : A.length = c.leftWord.length := List.length_map ..
  have hB : B.length = c.rightWord.length := List.length_map ..
  have hinit : x init = !c.strict := by
    change x (if c.strict then z else one) = !c.strict
    cases c.strict <;> simp [hz, hone]
  obtain ⟨hp, he⟩ := phase_fresh_compare_spec k c.leftWord c.rightWord z init x hz
  have hcmp := (binomial_bit_compare _ A B (!c.strict) (le_max_left ..) (le_max_right ..)).2
  constructor
  · change p.size = n+(binomialBitCompare (max A.length B.length) A B (!c.strict)).2
    rw [hcmp, hA, hB]
    exact hp
  · change p.program.run x p.outputs = (binomialBitCompare (max A.length B.length) A B (!c.strict)).1
    change p.program.run x p.outputs = (binomialBitCompare k A B (x init)).1 at he
    rw [hA, hB, ← hinit]
    exact he

/-- Applies every additional comparison and ANDs it with the seed bit.
The seed can be the first comparison, giving one conjunction per
remaining comparison. -/
def phaseFreshConjCompare {n : ℕ} (z one seed : Fin n) :
    List (PhaseCompareInput n) → PhaseFreshBlock n Fin
  | [] => ⟨n, .empty n, seed⟩
  | c :: cs =>
    let p := phaseFreshConjCompare z one seed cs
    let req := c.lift p
    let q := phaseFreshCompareWords req (p.lift z) (p.lift one)
    let t := (p.program.then q.program).push (.binary .and (q.lift p.outputs) q.outputs)
    ⟨q.size+1, t, Fin.last q.size⟩

/-- The conjunction keeps every original comparison in the ledger and
allocates one further wire per newly combined bit. -/
theorem phase_fresh_conj_compare_spec {n : ℕ} (z one seed : Fin n) (cs : List (PhaseCompareInput n))
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshConjCompare z one seed cs
    p.size = n+(cs.map fun c => (phaseReadComparison x c).2).sum+cs.length ∧
      p.program.run x p.outputs = (x seed && cs.all (fun c => (phaseReadComparison x c).1)) := by
  induction cs with
  | nil => simp [phaseFreshConjCompare, PhaseFreshProgram.run]
  | cons c cs ih =>
    let p := phaseFreshConjCompare z one seed cs
    let u := p.program.run x
    let req := c.lift p
    let q := phaseFreshCompareWords req (p.lift z) (p.lift one)
    let v := q.program.run u
    have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
    have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
    have hread : phaseReadComparison u req = phaseReadComparison x c := phase_read_comparison_lift c p x
    obtain ⟨hp, hrec⟩ := ih
    obtain ⟨hq, hcmp⟩ := phase_fresh_compare_words_spec req (p.lift z) (p.lift one) u huz huo
    rw [hread] at hq hcmp
    have hprev : v (q.lift p.outputs) = (x seed && cs.all (fun c => (phaseReadComparison x c).1)) :=
      (phase_fresh_block_lift_value q u _).trans hrec
    have hcur : v q.outputs = (phaseReadComparison x c).1 := hcmp
    constructor
    · change q.size+1 = n+((c::cs).map (fun c => (phaseReadComparison x c).2)).sum+(c::cs).length
      change q.size = p.size+(phaseReadComparison x c).2 at hq
      change p.size = n+(cs.map fun c => (phaseReadComparison x c).2).sum+cs.length at hp
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · change (Fin.snoc ((p.program.then q.program).run x)
        (((p.program.then q.program).run x) (q.lift p.outputs) && ((p.program.then q.program).run x) q.outputs) :
          Reg (q.size+1)) (Fin.last q.size) = _
      rw [Fin.snoc_last, phase_fresh_then_run]
      change (v (q.lift p.outputs) && v q.outputs) = _
      rw [hprev, hcur]
      simp only [List.all_cons, Bool.and_assoc]
      rw [Bool.and_comm (cs.all (fun c => (phaseReadComparison x c).1)) (phaseReadComparison x c).1]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
