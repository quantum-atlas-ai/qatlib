/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Gcd
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.AbelianSampling.ContinuedFractionRecoveryCorrected

@[expose] public section

/-!
# Bit registers for the permutation Euclidean quotients

In [Kitaev1995], Theorem 1, the remainders and quotient digits can stay
in bit lists between divisions. The zero flag is computed from the bits
of the current divisor.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The Euclidean quotient registers and Boolean gate count on one run.
The counted arithmetic includes all the nonzero tests. -/
def phaseBitDigits (w : ℕ) : ℕ → List Bool → List Bool → List (List Bool) × ℕ
  | 0, _, _ => ([], 0)
  | fuel+1, a, b =>
    let live := binomialBitAny b
    if live.1 then
      let div := binomialBitDivmod b a
      let rest := phaseBitDigits w fuel b (div.remainder.take w)
      (div.quotient :: rest.1, live.2 + div.gates + rest.2)
    else ([], live.2)

/-- For any bit word its decoded value fits in its length. -/
theorem phase_bit_word_bound (xs : List Bool) : binomialBitValue xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [binomialBitValue, Bool.toNat_false, Bool.toNat_true,
      List.length_cons, pow_succ] <;> omega

/-- The quotient registers decode to the exact Euclidean list when the
iteration allowance covers the required divisions. Each register has
width at most `w`, and each allowed iteration costs at most `22*w^2+w`
Boolean gates, including the nonzero test. -/
theorem phase_bit_digits_spec (w fuel : ℕ) (a b : List Bool)
    (ha : a.length ≤ w) (hb : b.length ≤ w)
    (hf : (euclidQuotients (binomialBitValue a) (binomialBitValue b)).length ≤ fuel) :
    let r := phaseBitDigits w fuel a b
    r.1.map binomialBitValue = euclidQuotients (binomialBitValue a) (binomialBitValue b) ∧
      (∀ d ∈ r.1, d.length ≤ w) ∧ r.2 ≤ fuel*(22*w^2+w) := by
  induction fuel generalizing a b with
  | zero =>
    have hz : euclidQuotients (binomialBitValue a) (binomialBitValue b) = [] :=
      List.length_eq_zero_iff.mp (by omega)
    simp [phaseBitDigits, hz]
  | succ fuel ih =>
    let live := binomialBitAny b
    have hg : live.2 = b.length := (binomial_bit_any b).2
    by_cases hz : live.1 = true
    · have hpos : 0 < binomialBitValue b :=
        Nat.pos_of_ne_zero ((binomial_bit_any b).1.mp hz)
      let div := binomialBitDivmod b a
      let rem := div.remainder.take w
      obtain ⟨hq, hr, hqw, _, _, hc⟩ := binomial_bit_divmod b a hpos
      have hbw : binomialBitValue b < 2^w :=
        (phase_bit_word_bound b).trans_le (Nat.pow_le_pow_right (by decide) hb)
      have hfit : binomialBitValue div.remainder < 2^w := by
        change binomialBitValue (binomialBitDivmod b a).remainder < _
        rw [hr]
        exact (Nat.mod_lt _ hpos).trans hbw
      have hv : binomialBitValue rem = binomialBitValue a % binomialBitValue b :=
        (binomial_bit_take_exact div.remainder w hfit).trans hr
      have hlen : rem.length ≤ w := by simp [rem]
      have ht : (euclidQuotients (binomialBitValue b) (binomialBitValue rem)).length ≤ fuel := by
        rw [euclidQuotients_eq _ _ hpos, List.length_cons] at hf
        rw [hv]
        omega
      obtain ⟨hrest, hwidth, hcost⟩ := ih b rem hb hlen ht
      have hd : div.gates ≤ 22*w^2 := by
        calc
          _ ≤ 11*a.length*(a.length+b.length) := hc
          _ ≤ 11*w*(w+w) := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.add_le_add ha hb)
          _ = _ := by ring
      rw [euclidQuotients_eq _ _ hpos]
      simp only [phaseBitDigits, show (binomialBitAny b).1 = true from hz, ite_true]
      change (div.quotient :: (phaseBitDigits w fuel b rem).1).map binomialBitValue = _ ∧
        (∀ d ∈ div.quotient :: (phaseBitDigits w fuel b rem).1, d.length ≤ w) ∧
        live.2 + div.gates + (phaseBitDigits w fuel b rem).2 ≤ _
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, hrest, hv]
        exact congrArg (fun x : ℕ => x :: euclidQuotients (binomialBitValue b)
          (binomialBitValue a % binomialBitValue b)) hq
      · intro d hm
        rcases List.mem_cons.mp hm with rfl | htail
        · exact hqw.le.trans ha
        · exact hwidth d htail
      · rw [hg, Nat.succ_mul]
        omega
    · have hzero : binomialBitValue b = 0 := by
        by_contra hn
        exact hz ((binomial_bit_any b).1.mpr hn)
      simp [phaseBitDigits, show (binomialBitAny b).1 ≠ true from hz, hzero, euclidQuotients]
      change live.2 ≤ (fuel+1)*(22*w^2+w)
      rw [hg, Nat.add_mul, one_mul]
      omega

/-- Each Euclidean digit of an ordered pair is positive and no greater
than its initial dividend. -/
theorem phase_euclid_digit_bound (a b : ℕ) (hab : b ≤ a) :
    ∀ d ∈ euclidQuotients a b, 0 < d ∧ d ≤ a := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · simp [hb, euclidQuotients]
    have hpos := Nat.pos_of_ne_zero hb
    rw [euclidQuotients_eq _ _ hpos]
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨Nat.div_pos hab hpos, Nat.div_le_self _ _⟩
    · have hmod := Nat.mod_lt a hpos
      obtain ⟨hp, hle⟩ := ih (a % b) hmod b hmod.le d hd
      exact ⟨hp, hle.trans hab⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
