/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationBitDigits
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateScan

@[expose] public section

/-!
# Fixed division columns for permutation phase recovery

[Kitaev1995], Theorem 1. Binary long division can keep the same circuit
shape for every dividend of the supplied width. Each column compares,
subtracts and multiplexes without a branch on a computed bit.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The fixed-width restoring divider. The trial remainder has one extra
position. Comparison, subtraction, and the mux are all evaluated at every
column. Projection drops the extra remainder wire. -/
def phaseFixedDivmod (w : ℕ) (ds : List Bool) : List Bool → BinomialDivisionResult
  | [] => ⟨[], List.replicate w false, 0, 0⟩
  | b :: bs =>
    let r := phaseFixedDivmod w ds bs
    let p := b :: r.remainder
    let cmp := binomialBitCompare (w+1) ds p true
    let sub := binomialBitSubtract (w+1) p ds true
    let next := phaseBitMux cmp.1 (w+1) (sub.1.1.take (w+1)) p
    ⟨cmp.1 :: r.quotient, next.take w, r.gates+cmp.2+sub.2+3*(w+1), r.columns+1⟩

/-- All-zero remainder wires represent zero at any width. -/
private theorem phase_fixed_zero_value (w : ℕ) :
    binomialBitValue (List.replicate w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, binomialBitValue, ih]

/-- The subtractor always evaluates six Boolean gates per bit even for
inputs that would give a negative ordinary difference. -/
theorem phase_subtract_cost (w : ℕ) (xs ys : List Bool) (c : Bool) :
    (binomialBitSubtract w xs ys c).2 = 6*w := by
  induction w generalizing xs ys c with
  | zero => rfl
  | succ w ih =>
    simp only [binomialBitSubtract, ih]
    omega

/-- The comparator evaluates five gates per column on every input. -/
private theorem phase_compare_cost (w : ℕ) (xs ys : List Bool) (c : Bool) :
    (binomialBitCompare w xs ys c).2 = 5*w := by
  induction w generalizing xs ys c with
  | zero => rfl
  | succ w ih =>
    simp only [binomialBitCompare, ih]
    omega

/-- The restoring divider always uses fourteen gates per trial
column regardless of the decoded divisor. -/
theorem phase_fixed_divmod_cost (w : ℕ) (ds xs : List Bool) :
    (phaseFixedDivmod w ds xs).gates = xs.length*(14*(w+1)) := by
  induction xs with
  | nil => simp [phaseFixedDivmod]
  | cons b bs ih =>
    simp only [phaseFixedDivmod, phase_compare_cost, phase_subtract_cost,
      List.length_cons, Nat.add_mul, one_mul] at ⊢
    rw [ih]
    omega

/-- The restoring divider computes exact quotient and remainder with
constant remainder width and exactly `14*(w+1)` gates per dividend bit. -/
theorem phase_fixed_divmod_spec (w : ℕ) (ds xs : List Bool) (hdw : ds.length ≤ w)
    (hd : 0 < binomialBitValue ds) :
    let r := phaseFixedDivmod w ds xs
    binomialBitValue r.quotient = binomialBitValue xs / binomialBitValue ds ∧
      binomialBitValue r.remainder = binomialBitValue xs % binomialBitValue ds ∧
      r.quotient.length = xs.length ∧ r.remainder.length = w ∧
      r.columns = xs.length ∧ r.gates = xs.length*(14*(w+1)) := by
  induction xs with
  | nil => simp [phaseFixedDivmod, phase_fixed_zero_value, binomialBitValue]
  | cons b bs ih =>
    let r := phaseFixedDivmod w ds bs
    let p := b :: r.remainder
    let cmp := binomialBitCompare (w+1) ds p true
    let sub := binomialBitSubtract (w+1) p ds true
    let next := phaseBitMux cmp.1 (w+1) (sub.1.1.take (w+1)) p
    obtain ⟨hq, hr, hlq, hlr, hcol, hgate⟩ := ih
    have hpw : p.length ≤ w+1 := by
      change r.remainder.length+1 ≤ w+1
      exact Nat.add_le_add_right hlr.le _
    have hdsw : ds.length ≤ w+1 := hdw.trans (Nat.le_succ _)
    have hD : binomialBitValue ds < 2^w :=
      (phase_bit_word_bound ds).trans_le (Nat.pow_le_pow_right (by decide) hdw)
    have hrD : binomialBitValue r.remainder < binomialBitValue ds :=
      hr ▸ Nat.mod_lt _ hd
    have hcmp : cmp.1 = true ↔ binomialBitValue ds ≤ binomialBitValue p := by
      simpa only [Bool.toNat_true, Nat.add_le_add_iff_right] using
        (binomial_bit_compare (w+1) ds p true hdsw hpw).1
    have hpV : binomialBitValue p = b.toNat+2*binomialBitValue r.remainder := rfl
    have hpD : binomialBitValue p < 2*binomialBitValue ds := by
      rw [hpV]
      have hbit : b.toNat ≤ 1 := by cases b <;> decide
      omega
    have hmux : binomialBitValue next = if cmp.1 then
        binomialBitValue p-binomialBitValue ds else binomialBitValue p := by
      change binomialBitValue (phaseBitMux cmp.1 (w+1) (sub.1.1.take (w+1)) p) = _
      rw [phase_bit_mux_value _ _ _ _ (by simp) hpw]
      by_cases ht : cmp.1 = true
      · obtain ⟨hs, _, hsw, _⟩ := binomial_bit_subtract (w+1) p ds hpw hdsw (hcmp.mp ht)
        change sub.1.1.length = w+1 at hsw
        rw [ite_eq_left ht, ite_eq_left ht, List.take_of_length_le hsw.le]
        exact hs
      · rw [ite_eq_right ht, ite_eq_right ht]
    have hnext : binomialBitValue next < binomialBitValue ds := by
      rw [hmux]
      split
      · omega
      · have hh := not_le.mp (fun hx => ‹cmp.1 ≠ true› (hcmp.mpr hx))
        exact hh
    have htake := binomial_bit_take_exact next w (hnext.trans hD)
    have hrest := (Nat.div_mod_unique hd).mp ⟨hq.symm, hr.symm⟩
    have hupd : binomialBitValue (b :: bs) / binomialBitValue ds =
        binomialBitValue (cmp.1 :: r.quotient) ∧
        binomialBitValue (b :: bs) % binomialBitValue ds = binomialBitValue (next.take w) := by
      apply (Nat.div_mod_unique hd).mpr
      refine ⟨?_, by rw [htake]; exact hnext⟩
      rw [htake, hmux]
      change (if cmp.1 then binomialBitValue p - binomialBitValue ds else binomialBitValue p) +
        binomialBitValue ds * (cmp.1.toNat + 2*binomialBitValue r.quotient) =
        b.toNat+2*binomialBitValue bs
      by_cases ht : cmp.1 = true
      · simp only [ht, ite_true, Bool.toNat_true]
        have hpd := hcmp.mp ht
        have hsub := Nat.sub_add_cancel hpd
        nlinarith only [hpV, hsub, hrest.1]
      · have he : cmp.1 = false := Bool.eq_false_iff.mpr ht
        simp only [he, Bool.false_eq_true, ite_false, Bool.toNat_false, zero_add]
        nlinarith only [hpV, hrest.1]
    change binomialBitValue (cmp.1 :: r.quotient) = _ ∧ binomialBitValue (next.take w) = _ ∧
      (cmp.1 :: r.quotient).length = (b :: bs).length ∧ (next.take w).length = w ∧
      r.columns+1 = bs.length+1 ∧ r.gates+cmp.2+sub.2+3*(w+1) = (bs.length+1)*(14*(w+1))
    have hlen : (next.take w).length = w := by
      simp only [List.length_take, show next.length = w+1 from phase_bit_mux_length _ _ _ _]
      exact min_eq_left (Nat.le_succ _)
    refine ⟨hupd.1.symm, hupd.2.symm, congrArg (·+1) hlq, hlen, congrArg (·+1) hcol, ?_⟩
    change r.gates = bs.length*(14*(w+1)) at hgate
    have hcomp : cmp.2 = 5*(w+1) := (binomial_bit_compare _ _ _ true hdsw hpw).2
    have hsub : sub.2 = 6*(w+1) := phase_subtract_cost _ _ _ _
    rw [hgate, hcomp, hsub, Nat.add_mul, one_mul]
    omega

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
