/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuadChar00.MainResults.Theorem2UnknownOrder
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Continued-fraction readout for an unknown Jacobi modulus

[VanDamHallgren2000], Algorithm 2 and Theorem 2, recover the modulus from a reduced Fourier
frequency. The decoder below checks rational continued-fraction convergents against a public
modulus bound. The guarantee concerns good measured bins, including rounded bins when the
Fourier length is not a multiple of the modulus. A probability bound for those bins requires a
separate analysis of the truncated periodic state.

[Source](https://arxiv.org/abs/quant-ph/0011067v2)
-/

set_option autoImplicit false

namespace Qatlib.Papers.QuadChar00.MainResults.JacobiDenominator

open GenContFract

/-- Return the first convergent within the reconstruction radius and denominator bound.
The fuel bound comes from termination of the rational continued fraction. -/
def decodeDenominator (bound bin length : ℕ) : Option ℕ :=
  let sample : ℚ := (bin : ℚ) / length
  let radius : ℚ := 1 / (2 * (bound : ℚ) ^ 2)
  ((List.range ((Int.fract sample).num.natAbs + 2)).map (GenContFract.of sample).convs
      |>.find? fun q => q.den ≤ bound && |sample - q| < radius).map Rat.den

/-- Taking a rational convergent commutes with passing to the real embedding. -/
private theorem cast_convs (x : ℚ) (k : ℕ) :
    (((GenContFract.of x).convs k : ℚ) : ℝ) = (GenContFract.of (x : ℝ)).convs k := by
  induction k generalizing x with
  | zero => rw [zeroth_conv_eq_h, zeroth_conv_eq_h, coe_of_h_rat_eq rfl]
  | succ k ih =>
    rw [convs_succ, convs_succ, Rat.cast_add, Rat.cast_div, Rat.cast_one, ih]
    have hfract : (((Int.fract x)⁻¹ : ℚ) : ℝ) = (Int.fract (x : ℝ))⁻¹ := by
      have hfloor : ((⌊x⌋ : ℤ) : ℝ) = (⌊(x : ℝ)⌋ : ℤ) := by
        simpa only [of_h_eq_floor, Rat.cast_intCast] using
          (coe_of_h_rat_eq (K := ℝ) (q := x) rfl)
      simp only [Int.fract, Rat.cast_inv, Rat.cast_sub, Rat.cast_intCast, hfloor]
    rw [hfract]
    simp

/-- The decoder's search includes every distinct convergent of its rational input. -/
private theorem exists_convs_lt_fuel (x q : ℚ) (h : ∃ k, (GenContFract.of x).convs k = q) :
    ∃ k < (Int.fract x).num.natAbs + 2, (GenContFract.of x).convs k = q := by
  let stop := (Int.fract x).num.natAbs + 1
  have hstop : (GenContFract.of x).TerminatedAt stop := by
    apply of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr
    apply IntFractPair.stream_isSeq x (n := stop)
    cases hs : IntFractPair.stream x stop with
    | none => rfl
    | some p =>
      have hn := IntFractPair.stream_nth_fr_num_le_fr_num_sub_n_rat hs
      have hp := Rat.num_nonneg.mpr (IntFractPair.nth_stream_fr_nonneg_lt_one hs).1
      have hx := Rat.num_nonneg.mpr (Int.fract_nonneg x)
      change p.fr.num ≤ (Int.fract x).num - (stop : ℤ) at hn
      simp only [stop, Nat.cast_add, Nat.cast_one, Int.natAbs_of_nonneg hx] at hn
      omega
  obtain ⟨k, hk⟩ := h
  by_cases hs : k ≤ stop
  · exact ⟨k, by omega, hk⟩
  · exact ⟨stop, by omega, (convs_stable_of_terminated (by omega) hstop).symm.trans hk⟩

/-- Two different reduced rationals have distance at least the reciprocal of the product of
their denominators. -/
private theorem denominator_separation {p q : ℚ} (h : p ≠ q) :
    1 / ((p.den : ℚ) * q.den) ≤ |p - q| := by
  have hp : (0 : ℚ) < p.den := by exact_mod_cast p.pos
  have hq : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  have hi : (1 : ℤ) ≤ |p.num * (q.den : ℤ) - q.num * (p.den : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (fun e => h (Rat.eq_iff_mul_eq_mul.mpr e)))
  have hi' : (1 : ℚ) ≤ |(p.num : ℚ) * q.den - (q.num : ℚ) * p.den| := by exact_mod_cast hi
  have he : (p - q) * ((p.den : ℚ) * q.den) =
      (p.num : ℚ) * q.den - (q.num : ℚ) * p.den := by
    calc
      _ = (p * p.den) * q.den - (q * q.den) * p.den := by ring
      _ = _ := by rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]
  apply (div_le_iff₀ (mul_pos hp hq)).mpr
  rwa [← abs_of_pos (mul_pos hp hq), ← abs_mul, he]

/-- A bin of the source Fourier readout recovers the unknown modulus if it lies in the
reconstruction radius around a unit frequency of that modulus. -/
theorem decode_denominator_of_close {bound bin length n y : ℕ} (hn : 0 < n)
    (hb : n ≤ bound) (hy : Nat.Coprime y n)
    (hclose : |(bin : ℚ) / length - (y : ℚ) / n| < 1 / (2 * (bound : ℚ) ^ 2)) :
    decodeDenominator bound bin length = some n := by
  let x : ℚ := (bin : ℚ) / length
  let q : ℚ := (y : ℚ) / n
  let radius : ℚ := 1 / (2 * (bound : ℚ) ^ 2)
  have hden : q.den = n :=
    Qatlib.Papers.QuadChar00.MainResults.theorem2_unit_fraction_den n y hn hy
  have hb' : (0 : ℚ) < bound := by exact_mod_cast (hn.trans_le hb)
  have hr : |x - q| < radius := hclose
  have hleg : |(x : ℝ) - q| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    have hh : |x - q| < 1 / (2 * (q.den : ℚ) ^ 2) := by
      refine hr.trans_le (one_div_le_one_div_of_le ?_ ?_)
      · positivity
      · rw [hden]
        gcongr
    simpa using (Rat.cast_lt (K := ℝ)).mpr hh
  obtain ⟨k, hk⟩ := Real.exists_convs_eq_rat hleg
  obtain ⟨j, hj, hq⟩ := exists_convs_lt_fuel x q ⟨k, by
    apply Rat.cast_injective (α := ℝ)
    rwa [cast_convs]⟩
  let candidates := (List.range ((Int.fract x).num.natAbs + 2)).map (GenContFract.of x).convs
  let valid : ℚ → Bool := fun p => p.den ≤ bound && |x - p| < radius
  have hvalid : valid q = true := by simp [valid, hden, hb, hr]
  have hmem : q ∈ candidates := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hq⟩
  have hex : ∃ p, candidates.find? valid = some p := by
    cases hf : candidates.find? valid with
    | none => exact False.elim (List.find?_eq_none.mp hf q hmem (by simpa using hvalid))
    | some p => exact ⟨p, rfl⟩
  obtain ⟨p, hp⟩ := hex
  have htest := List.find?_some hp
  have hptest : p.den ≤ bound ∧ |x - p| < radius := by simpa [valid] using htest
  have hpq : p = q := by
    by_contra hne
    have hsep : 1 / ((bound : ℚ) ^ 2) ≤ |p - q| := by
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans (denominator_separation hne)
      rw [sq]
      exact mul_le_mul (by exact_mod_cast hptest.1) (by exact_mod_cast hden ▸ hb)
        (by positivity) hb'.le
    have htri : |p - q| ≤ |x - p| + |x - q| := by
      simpa [abs_sub_comm p x] using abs_sub_le p x q
    have hsum : |x - p| + |x - q| < 1 / ((bound : ℚ) ^ 2) := by
      have hrad : radius + radius = 1 / ((bound : ℚ) ^ 2) := by
        dsimp [radius]
        ring
      rw [← hrad]
      exact add_lt_add hptest.2 hr
    exact (not_lt_of_ge hsep) (htri.trans_lt hsum)
  change (candidates.find? valid).map Rat.den = some n
  rw [hp, hpq]
  exact congrArg some hden

/-- Rounding a unit frequency down to a bin of any sufficiently long Fourier register lands in
the decoder's acceptance interval. No divisibility of the register length is required. -/
theorem decode_denominator_of_floor {bound length n y : ℕ} (hn : 0 < n) (hb : n ≤ bound)
    (hy : Nat.Coprime y n) (hsize : 2 * bound ^ 2 < length) :
    decodeDenominator bound (length * y / n) length = some n := by
  have hL : (0 : ℚ) < length := by exact_mod_cast (Nat.zero_le _ |>.trans_lt hsize)
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hlower : ((length * y / n : ℕ) : ℚ) * n ≤ (length : ℚ) * y := by
    exact_mod_cast Nat.div_mul_le_self (length * y) n
  have hupper : (length : ℚ) * y < (((length * y / n : ℕ) : ℚ) + 1) * n := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (length * y / n))
  apply decode_denominator_of_close hn hb hy
  rw [abs_sub_lt_iff]
  have hb' : (0 : ℚ) < bound := by exact_mod_cast hn.trans_le hb
  have hrad : 1 / (length : ℚ) < 1 / (2 * (bound : ℚ) ^ 2) := by
    have hsize' : 2 * (bound : ℚ) ^ 2 < length := by exact_mod_cast hsize
    exact one_div_lt_one_div_of_lt (by positivity) hsize'
  constructor
  · have hle : ((length * y / n : ℕ) : ℚ) / length ≤ (y : ℚ) / n := by
      apply (div_le_div_iff₀ hL hn').mpr
      rwa [mul_comm (y : ℚ)]
    have hpos : (0 : ℚ) < 1 / (length : ℚ) := by positivity
    linarith
  · have hlt : (y : ℚ) / n < (((length * y / n : ℕ) : ℚ) + 1) / length := by
      apply (div_lt_div_iff₀ hn' hL).mpr
      rwa [mul_comm (y : ℚ)]
    rw [add_div] at hlt
    linarith

end Qatlib.Papers.QuadChar00.MainResults.JacobiDenominator
