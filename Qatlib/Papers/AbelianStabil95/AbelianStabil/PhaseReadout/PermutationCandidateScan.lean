/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateWindow

@[expose] public section

/-!
# Boolean selection of a permutation phase candidate

[Kitaev1995], Theorem 1. An explicit Boolean scan selects the first pair
accepted by the phase-window test. The selection multiplexes both registers.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Selects a bit word using three Boolean gates per wire: two XOR gates
and one AND gate. Inputs shorter than the output are padded with zero. -/
def phaseBitMux (choose : Bool) : ℕ → List Bool → List Bool → List Bool
  | 0, _, _ => []
  | k+1, xs, ys =>
    let x := xs.headD false
    let y := ys.headD false
    (Bool.xor y (choose && Bool.xor x y)) :: phaseBitMux choose k xs.tail ys.tail

/-- The mux has the supplied output width. -/
theorem phase_bit_mux_length (choose : Bool) (w : ℕ) (xs ys : List Bool) :
    (phaseBitMux choose w xs ys).length = w := by
  induction w generalizing xs ys with
  | zero => rfl
  | succ w ih => simp [phaseBitMux, ih]

/-- Selection preserves the chosen natural value when its input fits
within the mux width. -/
theorem phase_bit_mux_value (choose : Bool) (w : ℕ) (xs ys : List Bool)
    (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    binomialBitValue (phaseBitMux choose w xs ys) =
      if choose then binomialBitValue xs else binomialBitValue ys := by
  induction w generalizing xs ys with
  | zero =>
    have hx0 : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy0 : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    subst ys
    simp [phaseBitMux, binomialBitValue]
  | succ w ih =>
    have hx' : xs.tail.length ≤ w := by rw [List.length_tail]; omega
    have hy' : ys.tail.length ≤ w := by rw [List.length_tail]; omega
    have hxs : binomialBitValue xs = (xs.headD false).toNat + 2*binomialBitValue xs.tail := by
      cases xs <;> rfl
    have hys : binomialBitValue ys = (ys.headD false).toNat + 2*binomialBitValue ys.tail := by
      cases ys <;> rfl
    change (Bool.xor (ys.headD false) (choose && Bool.xor (xs.headD false)
      (ys.headD false))).toNat + 2*binomialBitValue (phaseBitMux choose w xs.tail ys.tail) = _
    rw [ih _ _ hx' hy']
    cases choose
    · simp only [Bool.false_eq_true, ite_false]
      rw [hys]
      cases (xs.headD false) <;> cases (ys.headD false) <;> rfl
    · simp only [ite_true]
      rw [hxs]
      cases (xs.headD false) <;> cases (ys.headD false) <;> rfl

/-- The classical output wires and the Boolean gate counter of the scan. -/
structure PhaseScan where
  found : Bool
  numerator : List Bool
  denominator : List Bool
  gates : ℕ

/-- Interprets the output wires without charging any arithmetic to the
circuit. The pair of natural registers already denotes the rational. -/
def PhaseScan.read (s : PhaseScan) : Option ℚ :=
  if s.found then some ((binomialBitValue s.numerator : ℚ) / binomialBitValue s.denominator)
  else none

/-- Tests all pairs, and selects the first accepted pair using Boolean
multiplexers rather than a rational search. -/
def bitCandidateScan (w : ℕ) (y M B : List Bool) :
    List (List Bool × List Bool) → PhaseScan
  | [] => ⟨false, [], [], 0⟩
  | (p, q) :: cs =>
    let test := permutationCandidateBitTest y M B p q
    let tail := bitCandidateScan w y M B cs
    ⟨test.1 || tail.found,
      phaseBitMux test.1 w p tail.numerator,
      phaseBitMux test.1 w q tail.denominator,
      test.2 + 6*w + 1 + tail.gates⟩

/-- The register widths are bounded at every scan stage. -/
theorem bit_candidate_scan_width (w : ℕ) (y M B : List Bool)
    (cs : List (List Bool × List Bool)) :
    (bitCandidateScan w y M B cs).numerator.length ≤ w ∧
      (bitCandidateScan w y M B cs).denominator.length ≤ w := by
  cases cs with
  | nil => simp [bitCandidateScan]
  | cons c cs => rcases c with ⟨p, q⟩; simp [bitCandidateScan, phase_bit_mux_length]

/-- The scan charges at most `22*w^2 + 81*w + 15` gates per input
candidate, including its arithmetic test and the output multiplexers. -/
theorem bit_candidate_scan_cost (w : ℕ) (y M B : List Bool)
    (cs : List (List Bool × List Bool)) (hy : y.length ≤ w) (hM : M.length ≤ w)
    (hB : B.length ≤ w) (hc : ∀ c ∈ cs, c.1.length ≤ w ∧ c.2.length ≤ w) :
    (bitCandidateScan w y M B cs).gates ≤ cs.length * (22*w^2+81*w+15) := by
  induction cs with
  | nil => simp [bitCandidateScan]
  | cons c cs ih =>
    rcases c with ⟨p, q⟩
    obtain ⟨hp, hq⟩ := hc (p, q) (.head _)
    have htest := permutation_candidate_bit_test_cost y M B p q w hy hM hB hp hq
    have ht := ih (fun c h => hc c (.tail _ h))
    simp only [bitCandidateScan, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- On correctly sized, reduced candidates, Boolean selection agrees with
searching the rational candidates for their first accepted value. -/
theorem bit_candidate_scan_correct (w n y : ℕ) (ys Ms Bs : List Bool)
    (cs : List (List Bool × List Bool))
    (hy : binomialBitValue ys = y) (hM : binomialBitValue Ms = permutationPhaseGridSize n)
    (hB : binomialBitValue Bs = 2^n)
    (hc : ∀ c ∈ cs, c.1.length ≤ w ∧ c.2.length ≤ w ∧
      0 < binomialBitValue c.2 ∧ Nat.Coprime (binomialBitValue c.1) (binomialBitValue c.2)) :
    (bitCandidateScan w ys Ms Bs cs).read =
      (cs.map fun c => (binomialBitValue c.1 : ℚ) / binomialBitValue c.2).find?
        (fun r => decide (PermutationPhaseAccept n y r)) := by
  induction cs with
  | nil => simp [bitCandidateScan, PhaseScan.read]
  | cons c cs ih =>
    rcases c with ⟨p, q⟩
    obtain ⟨hp, hq, hq0, hcop⟩ := hc (p, q) (.head _)
    have ht := ih (fun c h => hc c (.tail _ h))
    let tail := bitCandidateScan w ys Ms Bs cs
    let t := (permutationCandidateBitTest ys Ms Bs p q).1
    obtain ⟨hN, hD⟩ := bit_candidate_scan_width w ys Ms Bs cs
    have he := permutation_candidate_bit_window n y ys Ms Bs p q hy hM hB hq0 hcop
    change (t = true ↔ PermutationPhaseAccept n y _) at he
    have htest : decide (PermutationPhaseAccept n y
        ((binomialBitValue p : ℚ) / binomialBitValue q)) = t := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, he]
    have hmN := phase_bit_mux_value t w p tail.numerator hp hN
    have hmD := phase_bit_mux_value t w q tail.denominator hq hD
    simp only [bitCandidateScan, PhaseScan.read, List.map_cons, List.find?_cons, htest]
    change (if t || tail.found then
        some ((binomialBitValue (phaseBitMux t w p tail.numerator) : ℚ) /
          binomialBitValue (phaseBitMux t w q tail.denominator)) else none) = _
    rw [hmN, hmD]
    cases t <;> simp_all [PhaseScan.read, tail]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
