/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedDivider

@[expose] public section

/-!
# Signed quotient and remainder on fixed-width Boolean words

[Kitaev1995], Section 4. Normalize a Euclidean remainder of a
signed dividend by a positive modulus with a fixed-width divider
and a constant number of Boolean word operations.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Read a sign bit followed by a separate little-endian magnitude word. -/
def aspSignedWordValue (negative : Bool) (ds : List Bool) : ℤ :=
  if negative then -(binomialBitValue ds : ℤ) else (binomialBitValue ds : ℤ)

/-- An OR of all magnitude bits tests whether the word is nonzero. -/
private theorem asp_word_any_iff (ds : List Bool) : ds.any id = true ↔ binomialBitValue ds ≠ 0 := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    cases d <;> simp [List.any, binomialBitValue, ih]

/-- Divide a signed value by a positive magnitude, returning
the magnitude of its quotient and its nonnegative remainder.
The quotient retains the input sign. -/
def aspSignedFixedDivmod (w : ℕ) (negative : Bool) (ds xs : List Bool) :
    BinomialDivisionResult :=
  let unsigned := phaseFixedDivmod w ds xs
  let adjust := negative && unsigned.remainder.any id
  let q := binomialBitAdd w unsigned.quotient [] adjust
  let r := binomialBitSubtract w ds unsigned.remainder true
  ⟨q.1, phaseBitMux adjust w r.1.1 unsigned.remainder,
    unsigned.gates + w + 1 + q.2 + r.2 + 3*w, unsigned.columns⟩

/-- Fixed-width division with a sign bit gives the exact Euclidean
quotient and remainder, with an explicit quadratic gate bound. -/
theorem asp_signed_fixed_divmod_spec (w : ℕ) (negative : Bool) (ds xs : List Bool)
    (hdw : ds.length ≤ w) (hxw : xs.length ≤ w) (hd : 0 < binomialBitValue ds) :
    let result := aspSignedFixedDivmod w negative ds xs
    aspSignedWordValue negative result.quotient =
        aspSignedWordValue negative xs / (binomialBitValue ds : ℤ) ∧
      (binomialBitValue result.remainder : ℤ) =
        aspSignedWordValue negative xs % (binomialBitValue ds : ℤ) ∧
      result.quotient.length = w+1 ∧ result.remainder.length = w ∧
      result.gates = xs.length*(14*(w+1)) + 15*w + 1 := by
  let u := phaseFixedDivmod w ds xs
  let c := negative && u.remainder.any id
  let q := binomialBitAdd w u.quotient [] c
  let r := binomialBitSubtract w ds u.remainder true
  let v := phaseBitMux c w r.1.1 u.remainder
  let A := binomialBitValue xs
  let D := binomialBitValue ds
  obtain ⟨hUq,hUr,hUqw,hUrw,_,hUc⟩ := phase_fixed_divmod_spec w ds xs hdw hd
  change binomialBitValue u.quotient = A/D at hUq
  have hsmall : binomialBitValue u.remainder < D := hUr ▸ Nat.mod_lt A hd
  have hUwidth : u.quotient.length ≤ w := hUqw ▸ hxw
  obtain ⟨hQ,hQw,hQc⟩ := binomial_bit_add w u.quotient [] c hUwidth (by simp)
  obtain ⟨hR,_,hRw,hRc⟩ := binomial_bit_subtract w ds u.remainder hdw hUrw.le hsmall.le
  have hV := phase_bit_mux_value c w r.1.1 u.remainder hRw.le hUrw.le
  have hVw := phase_bit_mux_length c w r.1.1 u.remainder
  have hE : (↑(A % D) : ℤ) + (D : ℤ)*(↑(A / D) : ℤ) = (A : ℤ) := by
    exact_mod_cast Nat.mod_add_div A D
  have hDp : 0 < (D : ℤ) := by exact_mod_cast hd
  have hRng : (↑(A % D) : ℤ) < (D : ℤ) := by exact_mod_cast Nat.mod_lt A hd
  change aspSignedWordValue negative q.1 = aspSignedWordValue negative xs / (D : ℤ) ∧
    (binomialBitValue v : ℤ) = aspSignedWordValue negative xs % (D : ℤ) ∧
    q.1.length = w+1 ∧ v.length = w ∧ u.gates+w+1+q.2+r.2+3*w = _
  have hQ' : binomialBitValue q.1 = A/D+c.toNat := by
    simpa only [binomialBitValue, Nat.add_zero, hUq] using hQ
  have hV' : binomialBitValue v = if c then D-A%D else A%D := by
    rw [hV, hR, hUr]
  have hSpec : aspSignedWordValue negative xs / (D : ℤ) = aspSignedWordValue negative q.1 ∧
      aspSignedWordValue negative xs % (D : ℤ) = (binomialBitValue v : ℤ) := by
    apply (Int.ediv_emod_unique hDp).mpr
    cases negative with
    | false =>
      have hc : c = false := rfl
      simp [hc] at hQ' hV'
      change (↑(binomialBitValue v) : ℤ) + (D : ℤ)*↑(binomialBitValue q.1) = (A : ℤ) ∧
        0 ≤ (↑(binomialBitValue v) : ℤ) ∧ (↑(binomialBitValue v) : ℤ) < (D : ℤ)
      rw [hQ', hV']
      exact ⟨hE, Int.natCast_nonneg _, hRng⟩
    | true =>
      by_cases hz : A%D = 0
      · have hFalse : u.remainder.any id = false :=
          Bool.eq_false_iff.mpr (fun h => (asp_word_any_iff _).mp h (hUr.trans hz))
        have hc : c = false := by simp [c, hFalse]
        simp [hc] at hQ' hV'
        simp only [aspSignedWordValue, ite_true, hQ', hV', hz, Nat.cast_zero]
        rw [hz, Nat.cast_zero, zero_add] at hE
        refine ⟨?_, Int.le_refl _, hDp⟩
        simpa only [mul_neg, zero_add, neg_inj] using hE
      · have hTrue : u.remainder.any id = true := (asp_word_any_iff _).mpr (hUr.symm ▸ hz)
        have hc : c = true := by simp [c, hTrue]
        simp [hc] at hQ' hV'
        have hCast : (↑(D-A%D) : ℤ) = (D : ℤ) - (↑(A%D) : ℤ) :=
          Int.ofNat_sub (Nat.mod_lt A hd).le
        have hPos : 0 < (↑(A%D) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        simp only [aspSignedWordValue, ite_true, hQ', hV', hCast, Nat.cast_add, Nat.cast_one]
        refine ⟨?_, by omega, by omega⟩
        nlinarith only [hE]
  refine ⟨hSpec.1.symm,hSpec.2.symm,hQw,hVw,?_⟩
  rw [hUc,hQc,hRc]
  omega

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
