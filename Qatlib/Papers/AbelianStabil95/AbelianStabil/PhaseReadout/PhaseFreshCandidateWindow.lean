/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshWindowProduct
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshComparisons

@[expose] public section

/-!
# An addressed acceptance bit for the rational window

[Kitaev1995], Theorem 1. Two cross-products and their padded sums feed
the two window comparisons. Three more comparisons give the strict
numerator and denominator range checks.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The four comparisons after the initial positivity check. -/
def phaseWindowComparisons {n : ℕ} (p q B : List (Fin n)) (a : PhaseWindowAddresses n) :
    List (PhaseCompareInput n) :=
  [⟨true, p, q⟩, ⟨false, q, B⟩, ⟨false, a.zProd, a.xPlus⟩, ⟨false, a.xProd, a.zPlus⟩]

/-- Computes all arithmetic and range tests before the scan can
select the candidate. -/
def phaseFreshCandidateWindow {n : ℕ} (y M B p q : List (Fin n)) (z one : Fin n) :
    PhaseFreshBlock n Fin :=
  let a := phaseFreshWindowProducts y M p q z
  let P := p.map a.lift
  let c := phaseFreshCompareWords ⟨true, [], P⟩ (a.lift z) (a.lift one)
  let cs := phaseWindowComparisons P (q.map a.lift) (B.map a.lift) a.outputs
  let t := phaseFreshConjCompare (c.lift (a.lift z)) (c.lift (a.lift one)) c.outputs
    (cs.map (fun k => k.lift c))
  ⟨t.size, a.program.then (c.program.then t.program), t.outputs⟩

set_option maxHeartbeats 600000 in
/-- The actual acceptance wire and its workspace exactly match the
fixed Boolean test, including strict inequalities and all four ANDs. -/
theorem phase_fresh_candidate_window_spec {n : ℕ} (y M B p q : List (Fin n)) (z one : Fin n)
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let a := phaseFreshCandidateWindow y M B p q z one
    let w := permutationCandidateBitTest
      (phaseReadWires x y) (phaseReadWires x M) (phaseReadWires x B) (phaseReadWires x p) (phaseReadWires x q)
    a.size = n+w.2 ∧ a.program.run x a.outputs = w.1 := by
  let a := phaseFreshWindowProducts y M p q z
  let u := a.program.run x
  let P := p.map a.lift
  let Q := q.map a.lift
  let D := B.map a.lift
  let c := phaseFreshCompareWords ⟨true, [], P⟩ (a.lift z) (a.lift one)
  let v := c.program.run u
  let cs := phaseWindowComparisons P Q D a.outputs
  let lifted := cs.map (fun k => k.lift c)
  let t := phaseFreshConjCompare (c.lift (a.lift z)) (c.lift (a.lift one)) c.outputs lifted
  let xb := binomialBitMul (phaseReadWires x y) (phaseReadWires x q)
  let zb := binomialBitMul (phaseReadWires x p) (phaseReadWires x M)
  let xq := phaseBitAdd xb.1 (phaseReadWires x q)
  let zq := phaseBitAdd zb.1 (phaseReadWires x q)
  let pos := phaseBitLt [] (phaseReadWires x p)
  let proper := phaseBitLt (phaseReadWires x p) (phaseReadWires x q)
  let bound := phaseBitLe (phaseReadWires x q) (phaseReadWires x B)
  let lo := phaseBitLe zb.1 xq.1
  let hi := phaseBitLe xb.1 zq.1
  have huZ : u (a.lift z) = false := (phase_fresh_block_lift_value a x z).trans hz
  have huO : u (a.lift one) = true := (phase_fresh_block_lift_value a x one).trans hone
  have hvZ : v (c.lift (a.lift z)) = false := (phase_fresh_block_lift_value c u _).trans huZ
  have hvO : v (c.lift (a.lift one)) = true := (phase_fresh_block_lift_value c u _).trans huO
  obtain ⟨ha, hxb, hzb, hxq, hzq⟩ := phase_fresh_window_products_spec y M p q z x hz
  change a.size = n+xb.2+zb.2+xq.2+zq.2 at ha
  change phaseReadWires u a.outputs.xProd = xb.1 at hxb
  change phaseReadWires u a.outputs.zProd = zb.1 at hzb
  change phaseReadWires u a.outputs.xPlus = xq.1 at hxq
  change phaseReadWires u a.outputs.zPlus = zq.1 at hzq
  have hP : phaseReadWires u P = phaseReadWires x p := phase_fresh_read_lift a x p
  have hQ : phaseReadWires u Q = phaseReadWires x q := phase_fresh_read_lift a x q
  have hD : phaseReadWires u D = phaseReadWires x B := phase_fresh_read_lift a x B
  have hpos : phaseReadComparison u ⟨true, [], P⟩ = pos := by
    change phaseBitLt [] (phaseReadWires u P) = pos
    rw [hP]
  obtain ⟨hc, hf⟩ := phase_fresh_compare_words_spec ⟨true, [], P⟩ (a.lift z) (a.lift one) u huZ huO
  rw [hpos] at hc hf
  change c.size = a.size+pos.2 at hc
  change v c.outputs = pos.1 at hf
  have hvals : cs.map (phaseReadComparison u) = [proper, bound, lo, hi] := by
    change [phaseBitLt (phaseReadWires u P) (phaseReadWires u Q),
      phaseBitLe (phaseReadWires u Q) (phaseReadWires u D),
      phaseBitLe (phaseReadWires u a.outputs.zProd) (phaseReadWires u a.outputs.xPlus),
      phaseBitLe (phaseReadWires u a.outputs.xProd) (phaseReadWires u a.outputs.zPlus)] = _
    rw [hP, hQ, hD, hxb, hzb, hxq, hzq]
  have hvals' : lifted.map (phaseReadComparison v) = [proper, bound, lo, hi] := by
    change (cs.map (fun k => k.lift c)).map (phaseReadComparison (c.program.run u)) = _
    rw [List.map_map]
    simpa only [Function.comp_def, phase_read_comparison_lift] using hvals
  have hlen : lifted.length = 4 := by
    change (cs.map (fun k => k.lift c)).length = 4
    rw [List.length_map]
    rfl
  obtain ⟨ht, htest⟩ := phase_fresh_conj_compare_spec (c.lift (a.lift z)) (c.lift (a.lift one))
    c.outputs lifted v hvZ hvO
  have hsum : (lifted.map (fun k => (phaseReadComparison v k).2)).sum = proper.2+bound.2+lo.2+hi.2 := by
    rw [← show ((lifted.map (phaseReadComparison v)).map Prod.snd) =
      lifted.map (fun k => (phaseReadComparison v k).2) from List.map_map]
    rw [hvals']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  have hbits : lifted.all (fun k => (phaseReadComparison v k).1) = (proper.1 && bound.1 && lo.1 && hi.1) := by
    rw [← show (lifted.map (phaseReadComparison v)).all Prod.fst =
      lifted.all (fun k => (phaseReadComparison v k).1) from List.all_map]
    rw [hvals']
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
  constructor
  · change t.size = n+(xb.2+zb.2+xq.2+zq.2+pos.2+proper.2+bound.2+lo.2+hi.2+4)
    change t.size = c.size+(lifted.map (fun k => (phaseReadComparison v k).2)).sum+lifted.length at ht
    rw [hsum, hlen] at ht
    omega
  · change (a.program.then (c.program.then t.program)).run x t.outputs =
      ((((pos.1 && proper.1) && bound.1) && lo.1) && hi.1)
    rw [phase_fresh_then_run, phase_fresh_then_run]
    change t.program.run v t.outputs = (v c.outputs && lifted.all (fun k => (phaseReadComparison v k).1)) at htest
    rw [hf, hbits] at htest
    simpa only [Bool.and_assoc] using htest

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
