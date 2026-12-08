/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseIntegerPermutationReadout

@[expose] public section

/-!
# Valid rational registers in the cyclic Fourier decoder

[Kitaev1995], Section 5, Equation (23). A successful fixed-shape
phase scan always has a positive denominator and a value in the
canonical rational interval. The endpoint bypass records zero
with denominator one.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Selecting an accepted candidate retains the strict numerator bound. -/
private theorem cyclic_candidate_scan_proper (w : ℕ) (y M B : List Bool)
    (cs : List (List Bool × List Bool))
    (hw : ∀ c ∈ cs, c.1.length ≤ w ∧ c.2.length ≤ w) :
    let s := bitCandidateScan w y M B cs
    s.found = true → binomialBitValue s.numerator < binomialBitValue s.denominator := by
  induction cs with
  | nil => simp [bitCandidateScan]
  | cons c cs ih =>
    let t := (permutationCandidateBitTest y M B c.1 c.2).1
    let s := bitCandidateScan w y M B cs
    obtain ⟨hN,hD⟩ := bit_candidate_scan_width w y M B cs
    obtain ⟨hn,hd⟩ := hw c List.mem_cons_self
    have hm := phase_bit_mux_value t w c.1 s.numerator hn hN
    have hq := phase_bit_mux_value t w c.2 s.denominator hd hD
    change (t || s.found) = true →
      binomialBitValue (phaseBitMux t w c.1 s.numerator) <
        binomialBitValue (phaseBitMux t w c.2 s.denominator)
    rw [hm,hq]
    by_cases ht : t = true
    · rw [ite_eq_left ht,ite_eq_left ht]
      intro _
      exact ((permutation_candidate_bit_test_iff _ _ _ _ _).mp ht).2.1
    · rw [ite_eq_right ht,ite_eq_right ht]
      intro h
      have hs : s.found = true := by
        simpa only [Bool.eq_false_iff.mpr ht, Bool.false_or] using h
      exact ih (fun c hc => hw c (List.mem_cons_of_mem _ hc)) hs

/-- The fixed-width prefix masks always produce bounded numerator
and denominator words, including the inactive slots. -/
private theorem cyclic_fixed_candidates_width (w : ℕ) (qs : List (Bool × List Bool)) :
    ∀ c ∈ (phaseFixedCandidates w qs).1, c.1.length ≤ w ∧ c.2.length ≤ w := by
  have hzip (flags : List Bool) (cs : List (List Bool × List Bool)) :
      ∀ c ∈ List.zipWith (phaseMaskCandidate w) flags cs, c.1.length ≤ w ∧ c.2.length ≤ w := by
    induction flags generalizing cs with
    | nil => simp
    | cons b bs ih =>
      cases cs with
      | nil => simp
      | cons a as =>
        intro c hc
        simp only [List.zipWith_cons_cons, List.mem_cons] at hc
        rcases hc with rfl | h
        · change (phaseBitMux b w a.1 []).length ≤ w ∧
            (phaseBitMux b w a.2 [true]).length ≤ w
          rw [phase_bit_mux_length,phase_bit_mux_length]
          exact ⟨le_rfl,le_rfl⟩
        · exact ih as c h
  exact hzip _ _

/-- The source endpoint selection preserves the strict numerator bound. -/
private theorem cyclic_phase_finish_proper (w : ℕ) (hw : 0 < w) (ys edge : List Bool) (s : PhaseScan)
    (hN : s.numerator.length ≤ w) (hD : s.denominator.length ≤ w)
    (hs : s.found = true → binomialBitValue s.numerator < binomialBitValue s.denominator) :
    (phaseBitFinish w ys edge s).found = true →
      binomialBitValue (phaseBitFinish w ys edge s).numerator <
        binomialBitValue (phaseBitFinish w ys edge s).denominator := by
  let z := (phaseBitLe ys [true]).1 || (phaseBitLe edge ys).1
  have hn := phase_bit_mux_value z w [] s.numerator (by simp) hN
  have hd := phase_bit_mux_value z w [true] s.denominator hw hD
  change (z || s.found) = true →
    binomialBitValue (phaseBitMux z w [] s.numerator) < binomialBitValue (phaseBitMux z w [true] s.denominator)
  rw [hn,hd]
  by_cases hz : z = true
  · rw [ite_eq_left hz,ite_eq_left hz]
    intro _
    decide
  · rw [ite_eq_right hz,ite_eq_right hz]
    intro h
    exact hs (by simpa only [Bool.eq_false_iff.mpr hz,Bool.false_or] using h)

/-- On every trial record with a reported phase, the actual bit
registers have a numerator strictly smaller than their denominator. -/
theorem cyclic_record_phase_proper (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    let r := phaseIntegerPermutationResult n s ω
    r.found = true → binomialBitValue r.numerator < binomialBitValue r.denominator := by
  let k := 2*n+2
  let f := 4*n+2
  let w := k*(f+1)
  let M := permutationPhaseGridSize n
  let a := phaseBitMux true k M.bits []
  let b := phaseBitMux true k (phaseIntegerGridBits n s ω) []
  let ds := phaseFixedDigits k f a b
  let cs := (phaseFixedCandidates w ds.1).1
  let t := bitCandidateScan w b a (2^n : ℕ).bits cs
  have hw : 0 < w := by dsimp [w,k,f]; positivity
  obtain ⟨hN,hD⟩ := bit_candidate_scan_width w b a (2^n : ℕ).bits cs
  have hi := cyclic_candidate_scan_proper w b a (2^n : ℕ).bits cs (cyclic_fixed_candidates_width _ _)
  exact cyclic_phase_finish_proper w hw b (M-1).bits t hN hD hi

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
