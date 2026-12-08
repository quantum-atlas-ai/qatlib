/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMultiply
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateBits

@[expose] public section

/-!
# Addressed cross-products for the permutation phase window

[Kitaev1995], Theorem 1. The candidate test needs the products of the
grid numerator with the candidate denominator and of the candidate
numerator with the grid denominator. Both products are also extended
by adding the candidate denominator.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- An addressed sum padded to the maximum input width. -/
def phaseFreshPaddedSum {n : ℕ} (xs ys : List (Fin n)) (z : Fin n) :
    PhaseFreshBlock n (fun m => List (Fin m)) :=
  phaseFreshAdd (max xs.length ys.length) xs ys z z

/-- An addressed sum exactly implements the padded Boolean addition
used by the phase window, with its original Boolean work count. -/
theorem phase_fresh_padded_sum_spec {n : ℕ} (xs ys : List (Fin n)) (z : Fin n) (x : Reg n)
    (hz : x z = false) :
    let p := phaseFreshPaddedSum xs ys z
    let r := phaseBitAdd (phaseReadWires x xs) (phaseReadWires x ys)
    p.size = n+r.2 ∧ phaseReadWires (p.program.run x) p.outputs = r.1 := by
  obtain ⟨hp, hv⟩ := phase_fresh_add_spec (max xs.length ys.length) xs ys z z x hz
  have hx : (phaseReadWires x xs).length = xs.length := List.length_map ..
  have hy : (phaseReadWires x ys).length = ys.length := List.length_map ..
  refine ⟨?_, ?_⟩
  · have hg := (phase_bit_add_spec (phaseReadWires x xs) (phaseReadWires x ys)).2.2
    rw [hx, hy] at hg
    exact hp.trans (congrArg (n+·) hg.symm)
  · rw [hz] at hv
    simpa only [phaseFreshPaddedSum, phaseBitAdd, hx, hy] using hv

/-- Computes a product and its padded sum with a third wire word,
retaining both result words for subsequent comparisons. -/
def phaseFreshProductAndSum {n : ℕ} (xs ys addend : List (Fin n)) (z : Fin n) :
    PhaseFreshBlock n (fun m => List (Fin m) × List (Fin m)) :=
  let p := phaseFreshMul ys z xs
  let q := phaseFreshPaddedSum p.outputs (addend.map p.lift) (p.lift z)
  ⟨q.size, p.program.then q.program, (p.outputs.map q.lift, q.outputs)⟩

/-- The retained product and sum words and their exact work agree
with the two original Boolean arithmetic stages. -/
theorem phase_fresh_product_sum_spec {n : ℕ} (xs ys addend : List (Fin n)) (z : Fin n) (x : Reg n)
    (hz : x z = false) :
    let p := phaseFreshProductAndSum xs ys addend z
    let t := binomialBitMul (phaseReadWires x xs) (phaseReadWires x ys)
    let r := phaseBitAdd t.1 (phaseReadWires x addend)
    let y := p.program.run x
    p.size = n+t.2+r.2 ∧ phaseReadWires y p.outputs.1 = t.1 ∧ phaseReadWires y p.outputs.2 = r.1 := by
  let p := phaseFreshMul ys z xs
  let u := p.program.run x
  let q := phaseFreshPaddedSum p.outputs (addend.map p.lift) (p.lift z)
  let t := binomialBitMul (phaseReadWires x xs) (phaseReadWires x ys)
  let r := phaseBitAdd t.1 (phaseReadWires x addend)
  have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  obtain ⟨hp, hmul⟩ := phase_fresh_mul_spec ys z xs x hz
  have hcount : t.2 = 5*xs.length^2+6*xs.length*ys.length := by
    have h := (binomial_bit_mul (phaseReadWires x xs) (phaseReadWires x ys)).2.2
    simpa only [t, phaseReadWires, List.length_map] using h
  change p.size = n+5*xs.length^2+6*xs.length*ys.length at hp
  change phaseReadWires u p.outputs = t.1 at hmul
  obtain ⟨hq, hsum⟩ := phase_fresh_padded_sum_spec p.outputs (addend.map p.lift) (p.lift z) u huz
  have hadd : phaseReadWires u (addend.map p.lift) = phaseReadWires x addend :=
    phase_fresh_read_lift p x addend
  change q.size = p.size+(phaseBitAdd (phaseReadWires u p.outputs) (phaseReadWires u (addend.map p.lift))).2 at hq
  change phaseReadWires (q.program.run u) q.outputs =
    (phaseBitAdd (phaseReadWires u p.outputs) (phaseReadWires u (addend.map p.lift))).1 at hsum
  rw [hmul, hadd] at hq hsum
  refine ⟨?_, ?_, ?_⟩
  · change q.size = n+t.2+r.2
    change q.size = p.size+r.2 at hq
    omega
  · change phaseReadWires ((p.program.then q.program).run x) (p.outputs.map q.lift) = t.1
    rw [phase_fresh_then_run]
    exact (phase_fresh_read_lift q u p.outputs).trans hmul
  · change phaseReadWires ((p.program.then q.program).run x) q.outputs = r.1
    rw [phase_fresh_then_run]
    exact hsum

/-- The four wire words appearing in the two rational-window inequalities. -/
structure PhaseWindowAddresses (n : ℕ) where
  xProd : List (Fin n)
  zProd : List (Fin n)
  xPlus : List (Fin n)
  zPlus : List (Fin n)

/-- Builds both cross-products and both shifted upper endpoints. -/
def phaseFreshWindowProducts {n : ℕ} (y M p q : List (Fin n)) (z : Fin n) :
    PhaseFreshBlock n PhaseWindowAddresses :=
  let a := phaseFreshProductAndSum y q q z
  let b := phaseFreshProductAndSum (p.map a.lift) (M.map a.lift) (q.map a.lift) (a.lift z)
  ⟨b.size, a.program.then b.program,
    ⟨a.outputs.1.map b.lift, b.outputs.1, a.outputs.2.map b.lift, b.outputs.2⟩⟩

/-- Both addressed products and sums reproduce the pure window test
and charge the same four Boolean work terms. -/
theorem phase_fresh_window_products_spec {n : ℕ} (y M p q : List (Fin n)) (z : Fin n)
    (v : Reg n) (hz : v z = false) :
    let a := phaseFreshWindowProducts y M p q z
    let x := binomialBitMul (phaseReadWires v y) (phaseReadWires v q)
    let zed := binomialBitMul (phaseReadWires v p) (phaseReadWires v M)
    let xq := phaseBitAdd x.1 (phaseReadWires v q)
    let zq := phaseBitAdd zed.1 (phaseReadWires v q)
    let u := a.program.run v
    a.size = n+x.2+zed.2+xq.2+zq.2 ∧
      phaseReadWires u a.outputs.xProd = x.1 ∧ phaseReadWires u a.outputs.zProd = zed.1 ∧
      phaseReadWires u a.outputs.xPlus = xq.1 ∧ phaseReadWires u a.outputs.zPlus = zq.1 := by
  let a := phaseFreshProductAndSum y q q z
  let w := a.program.run v
  let b := phaseFreshProductAndSum (p.map a.lift) (M.map a.lift) (q.map a.lift) (a.lift z)
  let x := binomialBitMul (phaseReadWires v y) (phaseReadWires v q)
  let zed := binomialBitMul (phaseReadWires v p) (phaseReadWires v M)
  let xq := phaseBitAdd x.1 (phaseReadWires v q)
  let zq := phaseBitAdd zed.1 (phaseReadWires v q)
  obtain ⟨ha, hxp, hxa⟩ := phase_fresh_product_sum_spec y q q z v hz
  have hwz : w (a.lift z) = false := (phase_fresh_block_lift_value a v z).trans hz
  obtain ⟨hb, hzp, hza⟩ := phase_fresh_product_sum_spec (p.map a.lift) (M.map a.lift) (q.map a.lift)
    (a.lift z) w hwz
  rw [phase_fresh_read_lift a v p, phase_fresh_read_lift a v M] at hb hzp hza
  rw [phase_fresh_read_lift a v q] at hb hza
  change a.size = n+x.2+xq.2 at ha
  change b.size = a.size+zed.2+zq.2 at hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change b.size = n+x.2+zed.2+xq.2+zq.2
    omega
  · change phaseReadWires ((a.program.then b.program).run v) (a.outputs.1.map b.lift) = x.1
    rw [phase_fresh_then_run]
    exact (phase_fresh_read_lift b w a.outputs.1).trans hxp
  · change phaseReadWires ((a.program.then b.program).run v) b.outputs.1 = zed.1
    rw [phase_fresh_then_run]
    exact hzp
  · change phaseReadWires ((a.program.then b.program).run v) (a.outputs.2.map b.lift) = xq.1
    rw [phase_fresh_then_run]
    exact (phase_fresh_read_lift b w a.outputs.2).trans hxa
  · change phaseReadWires ((a.program.then b.program).run v) b.outputs.2 = zq.1
    rw [phase_fresh_then_run]
    exact hza

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
