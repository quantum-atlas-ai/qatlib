/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateBits
public import Qatlib.Concepts.Execution.Precision.FinitePrecision.ComputableInput.BitRational.Gcd
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.AbelianSampling.ContinuedFractionRecoveryCorrected

@[expose] public section

/-!
# Boolean continued fraction evaluation

The quotient prefixes in [Kitaev1995], Theorem 1, admit a two-register
numerator and denominator recurrence. The bit implementation uses the
verified multiplication and addition circuits to evaluate this recurrence.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The numerator and denominator of a continued fraction before the source
leading zero. The empty tail has registers `(1, 0)`. -/
def phaseContinuant : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | d :: ds =>
    let t := phaseContinuant ds
    (d * t.1 + t.2, t.1)

/-- Positive digits give a positive numerator and coprime registers.
The natural registers evaluate the same rational as the continued fraction. -/
theorem phase_continuant_spec (ds : List ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    0 < (phaseContinuant ds).1 ∧
      Nat.Coprime (phaseContinuant ds).1 (phaseContinuant ds).2 ∧
      cfValue ds = ((phaseContinuant ds).1 : ℚ) / (phaseContinuant ds).2 := by
  induction ds with
  | nil => simp [phaseContinuant, cfValue]
  | cons d ds ih =>
    obtain ⟨hp, hc, hf⟩ := ih (fun u hu => hpos u (.tail _ hu))
    have hd : 0 < d := hpos d (.head _)
    let t := phaseContinuant ds
    change 0 < d*t.1+t.2 ∧ Nat.Coprime (d*t.1+t.2) t.1 ∧
      cfValue (d :: ds) = ((d*t.1+t.2 : ℕ) : ℚ) / t.1
    refine ⟨Nat.add_pos_left (Nat.mul_pos hd hp) _,
      (Nat.coprime_mul_right_add_left _ _ _).mpr hc.symm, ?_⟩
    have hne : (t.1 : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [cfValue_cons, hf, one_div_div]
    change (d : ℚ) + (t.2 : ℚ) / t.1 = ((d*t.1+t.2 : ℕ) : ℚ) / t.1
    push_cast
    field_simp

/-- Inserting the source leading zero exchanges the roles of the two
registers, including the empty prefix. -/
theorem phase_continuant_phase (ds : List ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    cfValue (0 :: ds) = ((phaseContinuant ds).2 : ℚ) / (phaseContinuant ds).1 := by
  rw [cfValue_zero_cons, (phase_continuant_spec ds hpos).2.2, one_div_div]

/-- If each digit fits in `k` bits then both continuants fit in
`k * (ds.length + 1)` bits. -/
theorem phase_continuant_width (ds : List ℕ) (k : ℕ) (hk : 0 < k)
    (hfit : ∀ d ∈ ds, d < 2^k) :
    (phaseContinuant ds).1 < 2^(k*(ds.length+1)) ∧
      (phaseContinuant ds).2 < 2^(k*(ds.length+1)) := by
  induction ds with
  | nil =>
    have h : 1 < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
    simpa [phaseContinuant] using And.intro h (pow_pos (show (0 : ℕ) < 2 by decide) k)
  | cons d ds ih =>
    obtain ⟨hp, hq⟩ := ih (fun u hu => hfit u (.tail _ hu))
    have hd : d + 1 ≤ 2^k := hfit d (.head _)
    let t := phaseContinuant ds
    let T := 2^(k*(ds.length+1))
    have hs : 2 ^ (k * ((d :: ds).length + 1)) = 2^k*T := by
      rw [List.length_cons, show k*(ds.length+1+1) = k + k*(ds.length+1) by ring,
        pow_add]
    rw [hs]
    change d*t.1+t.2 < 2^k*T ∧ t.1 < 2^k*T
    have hh : d*t.1+t.2 < (d+1)*T := by
      rw [add_mul, one_mul]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left d hp.le) hq
    have hmul := Nat.mul_le_mul_right T hd
    have hT : T ≤ 2^k*T := by
      calc
        T = 1*T := (one_mul T).symm
        _ ≤ _ := Nat.mul_le_mul_right T (Nat.one_le_of_lt (pow_pos (by decide) _))
    exact ⟨hh.trans_le hmul, hp.trans_le hT⟩

/-- A fixed-width bit evaluator for a continued fraction prefix, returning
both registers and the accumulated Boolean gate count. Truncation selects
low wires. The correctness theorem gives the conditions for exactness. -/
def bitContinuant (w : ℕ) : List (List Bool) → (List Bool × List Bool) × ℕ
  | [] => (([true].take w, []), 0)
  | d :: ds =>
    let t := bitContinuant w ds
    let u := binomialBitMul d t.1.1
    let v := phaseBitAdd u.1 t.1.2
    ((v.1.take w, t.1.1), u.2 + v.2 + t.2)

/-- Continuant output wires have width at most `w`, and each quotient
adds at most `11*w^2 + 15*w` Boolean gates. -/
theorem bit_continuant_cost (w : ℕ) (ds : List (List Bool))
    (hfit : ∀ d ∈ ds, d.length ≤ w) :
    (bitContinuant w ds).1.1.length ≤ w ∧ (bitContinuant w ds).1.2.length ≤ w ∧
      (bitContinuant w ds).2 ≤ ds.length * (11*w^2+15*w) := by
  induction ds with
  | nil => simp [bitContinuant, List.length_take]
  | cons d ds ih =>
    obtain ⟨hp, hq, ht⟩ := ih (fun u hu => hfit u (.tail _ hu))
    have hd : d.length ≤ w := hfit d (.head _)
    let t := bitContinuant w ds
    let u := binomialBitMul d t.1.1
    let v := phaseBitAdd u.1 t.1.2
    have huLen : u.1.length ≤ 3*w := by
      have hh := (binomial_bit_mul d t.1.1).2.1
      change u.1.length ≤ 2*d.length+t.1.1.length at hh
      have hwidth : t.1.1.length ≤ w := hp
      omega
    have hu : u.2 ≤ 11*w^2 := by
      change (binomialBitMul d t.1.1).2 ≤ _
      rw [(binomial_bit_mul _ _).2.2]
      nlinarith only [Nat.pow_le_pow_left hd 2, Nat.mul_le_mul hd hp]
    have hv : v.2 ≤ 15*w := by
      change (phaseBitAdd u.1 t.1.2).2 ≤ _
      rw [(phase_bit_add_spec _ _).2.2]
      have hm : max u.1.length t.1.2.length ≤ 3*w := max_le huLen (hq.trans (by omega))
      omega
    change (v.1.take w).length ≤ w ∧ t.1.1.length ≤ w ∧
      u.2 + v.2 + t.2 ≤ (d :: ds).length * (11*w^2+15*w)
    refine ⟨by simp [List.length_take], hp, ?_⟩
    rw [List.length_cons, Nat.add_mul, one_mul]
    have hadd : u.2+v.2 ≤ 11*w^2+15*w := Nat.add_le_add hu hv
    exact (Nat.add_le_add hadd ht).trans_eq (Nat.add_comm _ _)

/-- A width large enough for the continuant bound makes the bit evaluator
exact on both natural registers. -/
theorem bit_continuant_correct (w k : ℕ) (ds : List (List Bool)) (hk : 0 < k)
    (hw : k*(ds.length+1) ≤ w) (hfit : ∀ d ∈ ds, binomialBitValue d < 2^k) :
    let t := bitContinuant w ds
    let u := phaseContinuant (ds.map binomialBitValue)
    binomialBitValue t.1.1 = u.1 ∧ binomialBitValue t.1.2 = u.2 := by
  induction ds with
  | nil =>
    have hw0 : 0 < w := by simpa using hk.trans_le (show k ≤ w by simpa using hw)
    have hbit : binomialBitValue ([true] : List Bool) < 2^w := by
      simpa [binomialBitValue] using (one_lt_pow₀ (show (1 : ℕ) < 2 by decide) hw0.ne')
    simpa [bitContinuant, phaseContinuant, binomialBitValue] using
      binomial_bit_take_exact [true] w hbit
  | cons d ds ih =>
    have ht : k*(ds.length+1) ≤ w := by
      apply le_trans _ hw
      gcongr
      simp
    obtain ⟨hp, hq⟩ := ih ht (fun u hu => hfit u (.tail _ hu))
    let t := bitContinuant w ds
    let u := phaseContinuant (ds.map binomialBitValue)
    let product := binomialBitMul d t.1.1
    let sum := phaseBitAdd product.1 t.1.2
    have hv : binomialBitValue sum.1 = binomialBitValue d * u.1 + u.2 := by
      change binomialBitValue (phaseBitAdd (binomialBitMul d t.1.1).1 t.1.2).1 = _
      rw [(phase_bit_add_spec _ _).1, (binomial_bit_mul _ _).1, hp, hq]
    have hwidth := (phase_continuant_width ((d :: ds).map binomialBitValue) k hk (by
      simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        using hfit)).1
    rw [List.length_map] at hwidth
    change binomialBitValue d * u.1 + u.2 < _ at hwidth
    have hb : binomialBitValue sum.1 < 2^w := by
      rw [hv]
      exact hwidth.trans_le (Nat.pow_le_pow_right (by decide) hw)
    exact ⟨(binomial_bit_take_exact sum.1 w hb).trans hv, hp⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
