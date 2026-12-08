/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationPhaseBoolean
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedCandidates
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedDigits

@[expose] public section

/-!
# Fixed-shape Boolean decoding of the source permutation phase

[Kitaev1995], Theorem 1. A fixed number of Euclidean slots and the
same number of candidate evaluations are used on every measured word.
The extra slots are masked in the numerical registers before selection.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Runs the fixed-shape decoder on a measured numerator word. The two
padding muxes have constant enabled flags and are included in the ledger. -/
def permutationPhaseFixedBoolean (n : ℕ) (ys : List Bool) : PhaseScan :=
  let k := 2*n+2
  let f := 4*n+2
  let w := k*(f+1)
  let M := permutationPhaseGridSize n
  let a := phaseBitMux true k M.bits []
  let b := phaseBitMux true k ys []
  let ds := phaseFixedDigits k f a b
  let cs := phaseFixedCandidates w ds.1
  let s := bitCandidateScan w b a (2^n : ℕ).bits cs.1
  let z := phaseBitFinish w b (M-1).bits s
  { z with gates := z.gates + ds.2 + cs.2 + 6*k }

/-- All scheduled slots lead to the same first accepted phase as the
original rational decoder. The Boolean gate bound includes the fixed
quotient, prefix, mask, scan, and endpoint operations. -/
theorem permutation_phase_fixed_boolean_spec (n : ℕ) (ys : List Bool)
    (hY : binomialBitValue ys < permutationPhaseGridSize n) (hy : ys.length ≤ 2*n+2) :
    let k := 2*n+2
    let f := 4*n+2
    let w := k*(f+1)
    let r := permutationPhaseFixedBoolean n ys
    r.read = permutationPhaseCfDecode n (binomialBitValue ys) ∧
      r.gates ≤ f*(14*k^2+18*k) + (f+1)*f*(11*w^2+15*w) +
        6*w*(f+1) + (f+1)*(22*w^2+81*w+15) + 16*w+2+6*k := by
  let y := binomialBitValue ys
  let k := 2*n+2
  let f := 4*n+2
  let w := k*(f+1)
  let M := permutationPhaseGridSize n
  let a := phaseBitMux true k M.bits []
  let b := phaseBitMux true k ys []
  let ds := phaseFixedDigits k f a b
  let cs := phaseFixedCandidates w ds.1
  let s := bitCandidateScan w b a (2^n : ℕ).bits cs.1
  let z := phaseBitFinish w b (M-1).bits s
  let qs := euclidQuotients M y
  let m := qs.length
  have hk : 0 < k := by dsimp [k]; omega
  have hkw : k ≤ w := by
    calc
      k = k*1 := (mul_one k).symm
      _ ≤ k*(f+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
  have hMw : M < 2^k := by
    unfold M permutationPhaseGridSize k
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hM : M.bits.length ≤ k := by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hMw
  have hE : (M-1).bits.length ≤ k := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt hMw)
  have hB : (2^n : ℕ).bits.length ≤ k := by
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) _)
    dsimp only [k]
    omega
  have hf : m ≤ f := by
    have h := permutation_phase_candidate_count n y hY
    simp only [permutationPhaseCandidates, List.length_map, List.length_range] at h
    dsimp only [m, qs, M, f]
    omega
  have hpad (xs : List Bool) (hl : xs.length ≤ k) :
      binomialBitValue (phaseBitMux true k xs []) = binomialBitValue xs := by
    simpa only [ite_true] using phase_bit_mux_value true k xs [] hl (by simp)
  have ha : binomialBitValue a = M := (hpad M.bits hM).trans (binomial_bit_value_bits _)
  have hb : binomialBitValue b = y := hpad ys hy
  have haW : a.length ≤ w := (show a.length = k from phase_bit_mux_length ..).le.trans hkw
  have hbW : b.length ≤ w := (show b.length = k from phase_bit_mux_length ..).le.trans hkw
  have hda : (euclidQuotients (binomialBitValue a) (binomialBitValue b)).length ≤ f := by
    rw [ha, hb]
    exact hf
  obtain ⟨hlen, hwidth, hdiv, hflag, hgate⟩ := phase_fixed_digits_spec k f a b hk
    (phase_bit_mux_length ..) (phase_bit_mux_length ..) hda
  rw [ha, hb] at hdiv hflag
  change ds.1.map Prod.fst = List.replicate m true ++ List.replicate (f-m) false at hflag
  have hflags : ds.1.map Prod.fst = List.replicate m true ++ List.replicate (ds.1.length-m) false := by
    rw [hlen]
    exact hflag
  have hreal : (ds.1.take m).map (fun d => binomialBitValue d.2) = qs := by
    have ht := phase_active_slot_values ds.1 m hflags
    rw [List.map_map, Function.comp_def] at ht
    exact ht.symm.trans hdiv
  have hfit (d : Bool × List Bool) (hd : d ∈ ds.1) : d.2.length ≤ w := (hwidth d hd).le.trans hkw
  have hr (d : Bool × List Bool) (hd : d ∈ ds.1.take m) :
      0 < binomialBitValue d.2 ∧ binomialBitValue d.2 < 2^k := by
    have hm : binomialBitValue d.2 ∈ qs := by
      rw [← hreal]
      exact List.mem_map_of_mem hd
    obtain ⟨hp, hle⟩ := phase_euclid_digit_bound M y hY.le _ hm
    exact ⟨hp, hle.trans_lt hMw⟩
  obtain ⟨hvals, hvalid⟩ := phase_fixed_candidates_spec w k m ds.1 hk
    (by rw [hlen]) (hlen ▸ hf) hflags hfit hr
  rw [hreal, hlen] at hvals
  have hs := bit_candidate_scan_correct w n y b a (2^n : ℕ).bits cs.1 hb
    ha (binomial_bit_value_bits _) hvalid
  change s.read = (cs.1.map phasePairValue).find? _ at hs
  rw [hvals, List.find?_append] at hs
  have hreject : (List.replicate (f-m) (0 : ℚ)).find?
      (fun r => decide (PermutationPhaseAccept n y r)) = none := by
    apply List.find?_eq_none.mpr
    intro r hr hacc
    have hzero := (List.mem_replicate.mp hr).2
    subst r
    exact (lt_irrefl (0 : ℚ)) (of_decide_eq_true hacc).1
  rw [hreject, Option.or_none] at hs
  obtain ⟨hlenC, hgC⟩ := phase_fixed_candidates_cost w ds.1 hfit
  rw [hlen] at hlenC hgC
  have hsg := bit_candidate_scan_cost w b a (2^n : ℕ).bits cs.1
    hbW haW (hB.trans hkw)
    (fun c hc => ⟨(hvalid c hc).1, (hvalid c hc).2.1⟩)
  change s.gates ≤ cs.1.length*(22*w^2+81*w+15) at hsg
  rw [show cs.1.length = f+1 from hlenC] at hsg
  obtain ⟨hN, hD⟩ := bit_candidate_scan_width w b a (2^n : ℕ).bits cs.1
  obtain ⟨hread, hzg⟩ := phase_bit_finish_spec w n y b (M-1).bits s (hk.trans_le hkw)
    hb (binomial_bit_value_bits _) hbW (hE.trans hkw) hN hD
  change z.read = permutationPhaseCfDecode n y ∧ z.gates + ds.2 + cs.2 + 6*k ≤ _
  refine ⟨?_, ?_⟩
  · simpa only [hs, permutationPhaseCfDecode, permutationPhaseCandidates, M, m, qs] using hread
  · change ds.2 = f*(14*k^2+18*k) at hgate
    change cs.2 ≤ (f+1)*f*(11*w^2+15*w)+6*w*(f+1) at hgC
    change z.gates ≤ s.gates+16*w+2 at hzg
    change z.gates+ds.2+cs.2+6*k ≤ f*(14*k^2+18*k)+(f+1)*f*(11*w^2+15*w)+
      6*w*(f+1)+(f+1)*(22*w^2+81*w+15)+16*w+2+6*k
    omega

/-- On the wrapped source window the fixed-shape Boolean registers
represent the exact permutation eigenphase. -/
theorem permutation_phase_fixed_boolean_recovers (n : ℕ) (ys : List Bool) (hn : 0 < n)
    (hy : ys.length ≤ 2*n+2) (hY : binomialBitValue ys < permutationPhaseGridSize n)
    (r : ℚ) (hr : 0 ≤ r) (hr1 : r < 1) (hd : r.den ≤ 2^n)
    (hw : ∃ m : ℤ, |(binomialBitValue ys : ℚ) / permutationPhaseGridSize n - r + m| ≤
      1 / (permutationPhaseGridSize n : ℚ)) :
    (permutationPhaseFixedBoolean n ys).read = some r := by
  rw [(permutation_phase_fixed_boolean_spec n ys hY hy).1]
  exact permutation_phase_cf_decode_correct n _ hn hY r hr hr1 hd hw

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
