/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedDivider
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Binary conversion from the rational phase word to the cyclic label

[Kitaev1995], Section 5, Equation (23). For the phase word
`p/d`, the source positive cyclic label is the residue of
the negative of `q*p/d`. A fixed-width Boolean multiply,
divide, subtract and remainder word performs this conversion.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The bit operations that recover the label in the source's positive
Fourier convention from the negative phase output of the readout. -/
def cyclicFixedLabelBits (w : ℕ) (qs : List Bool) (s : PhaseScan) : List Bool × ℕ :=
  let p := binomialBitMul qs s.numerator
  let d := phaseFixedDivmod w s.denominator p.1
  let neg := binomialBitSubtract w qs (d.quotient.take w) true
  let r := phaseFixedDivmod w qs neg.1.1
  (phaseBitMux s.found w r.remainder [], p.2+d.gates+neg.2+r.gates+3*w)

/-- The actual binary word returns the exact residue and has
quadratic Boolean gate count on the bounded input registers. -/
theorem cyclic_fixed_label_bits_spec (w : ℕ) (qs : List Bool) (s : PhaseScan)
    (hqs : qs.length ≤ w) (hpw : s.numerator.length ≤ w) (hdw : s.denominator.length ≤ w)
    (hq : 0 < binomialBitValue qs) (hd : 0 < binomialBitValue s.denominator)
    (hp : binomialBitValue s.numerator < binomialBitValue s.denominator) (hfound : s.found = true) :
    let y := cyclicFixedLabelBits w qs s
    binomialBitValue y.1 =
      (binomialBitValue qs -
        binomialBitValue qs*binomialBitValue s.numerator / binomialBitValue s.denominator) %
        binomialBitValue qs ∧
    y.1.length = w ∧ y.2 ≤ 11*w^2+56*w*(w+1)+9*w := by
  let q := binomialBitValue qs
  let P := binomialBitValue s.numerator
  let D := binomialBitValue s.denominator
  let p := binomialBitMul qs s.numerator
  let d := phaseFixedDivmod w s.denominator p.1
  let neg := binomialBitSubtract w qs (d.quotient.take w) true
  let r := phaseFixedDivmod w qs neg.1.1
  obtain ⟨hpv,hpl,hpg⟩ := binomial_bit_mul qs s.numerator
  obtain ⟨hdv,_,_,_,_,hdg⟩ := phase_fixed_divmod_spec w s.denominator p.1 hdw hd
  have hqmax : q < 2^w := (phase_bit_word_bound qs).trans_le
    (Nat.pow_le_pow_right (by decide) hqs)
  have hdiv : q*P / D < q := (Nat.div_lt_iff_lt_mul hd).mpr
    (Nat.mul_lt_mul_of_pos_left hp hq)
  change binomialBitValue d.quotient = binomialBitValue p.1 / D at hdv
  rw [hpv] at hdv
  have htake : binomialBitValue (d.quotient.take w) = q*P / D :=
    (binomial_bit_take_exact d.quotient w (hdv.symm ▸ hdiv.trans hqmax)).trans hdv
  have hsmall : binomialBitValue (d.quotient.take w) ≤ q := htake.symm ▸ hdiv.le
  obtain ⟨hn,_,hnl,hng⟩ := binomial_bit_subtract w qs (d.quotient.take w) hqs (by simp) hsmall
  obtain ⟨_,hr,_,hrl,_,hrg⟩ := phase_fixed_divmod_spec w qs neg.1.1 hqs hq
  change neg.1.1.length = w at hnl
  change binomialBitValue neg.1.1 = q - binomialBitValue (d.quotient.take w) at hn
  change binomialBitValue r.remainder = binomialBitValue neg.1.1 % q at hr
  have hy := phase_bit_mux_value s.found w r.remainder [] hrl.le (by simp)
  refine ⟨?_, phase_bit_mux_length _ _ _ _, ?_⟩
  · change binomialBitValue (phaseBitMux s.found w r.remainder []) = (q-q*P/D)%q
    rw [hy, ite_eq_left hfound, hr, hn, htake]
  · change p.2+d.gates+neg.2+r.gates+3*w ≤ _
    change p.2 = 5*qs.length^2+6*qs.length*s.numerator.length at hpg
    change d.gates = p.1.length*(14*(w+1)) at hdg
    change neg.2 = 6*w at hng
    change r.gates = neg.1.1.length*(14*(w+1)) at hrg
    change p.1.length ≤ 2*qs.length+s.numerator.length at hpl
    have hpl' : p.1.length ≤ 3*w := by omega
    have hpgu : p.2 ≤ 11*w^2 := by
      rw [hpg]
      calc
        _ ≤ 5*w^2+6*w*w := by gcongr
        _ = _ := by ring
    rw [hdg, hng, hrg, hnl]
    calc
      _ ≤ 11*w^2+3*w*(14*(w+1))+6*w+w*(14*(w+1))+3*w := by gcongr
      _ = _ := by ring

/-- If the recorded rational phase is the exact negative eigenphase, the
binary converter writes the original cyclic label on its output. -/
theorem cyclic_fixed_label_bits_recovers {q : ℕ} [NeZero q] (a : ZMod q)
    (w : ℕ) (qs : List Bool) (s : PhaseScan) (hqs : qs.length ≤ w)
    (hpw : s.numerator.length ≤ w) (hdw : s.denominator.length ≤ w)
    (hq : binomialBitValue qs = q) (hd : 0 < binomialBitValue s.denominator)
    (hph : s.read = some (((-a).val : ℚ)/(q : ℚ))) :
    (binomialBitValue (cyclicFixedLabelBits w qs s).1 : ZMod q) = a := by
  let P := binomialBitValue s.numerator
  let D := binomialBitValue s.denominator
  have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
  have hf : s.found = true := by
    by_cases hf' : s.found = true
    · exact hf'
    · simp [PhaseScan.read, hf'] at hph
  have hpq : (P : ℚ)/D = ((-a).val : ℚ)/q := by
    simpa [PhaseScan.read, hf] using hph
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hd
  have hqQpos : (0 : ℚ) < q := by exact_mod_cast hqpos
  have hp : P < D := by
    have hA : ((-a).val : ℚ) < q := by exact_mod_cast (-a).val_lt
    have hp1 : (P : ℚ)/D < 1 := by rw [hpq]; exact (div_lt_one hqQpos).mpr hA
    exact_mod_cast (div_lt_one hDpos).mp hp1
  have hprodQ : (q : ℚ)*P = D*((-a).val : ℚ) := by
    have h' := (div_eq_div_iff hDpos.ne' hqQpos.ne').mp hpq
    linarith only [h']
  have hprod : q*P = D*(-a).val := by exact_mod_cast hprodQ
  have hquot : q*P/D = (-a).val := by rw [hprod, Nat.mul_comm, Nat.mul_div_cancel _ hd]
  have hy := (cyclic_fixed_label_bits_spec w qs s hqs hpw hdw (hq.symm ▸ hqpos) hd hp hf).1
  change binomialBitValue (cyclicFixedLabelBits w qs s).1 = (binomialBitValue qs -
    binomialBitValue qs*P/D)%binomialBitValue qs at hy
  rw [hy, hq, hquot]
  rw [ZMod.natCast_mod]
  rw [Nat.cast_sub (-a).val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
