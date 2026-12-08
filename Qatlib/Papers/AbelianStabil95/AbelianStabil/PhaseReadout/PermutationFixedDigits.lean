/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedDivider

@[expose] public section

/-!
# Fixed-shape Euclidean division for permutation phase recovery

[Kitaev1995], Theorem 1. Replacing a zero divisor by the constant one
allows the Boolean quotient generator to execute all scheduled divisions.
Every slot keeps the original nonzero flag to distinguish the real digits.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- A fixed number of Euclidean slots, each storing a nonzero flag and a
word of quotient bits. All slots perform division, including those after
termination, where the divisor is replaced by one. -/
def phaseFixedDigits (w : ℕ) : ℕ → List Bool → List Bool → List (Bool × List Bool) × ℕ
  | 0, _, _ => ([], 0)
  | fuel+1, a, b =>
    let live := binomialBitAny b
    let safe := phaseBitMux live.1 w b [true]
    let div := phaseFixedDivmod w safe a
    let tail := phaseFixedDigits w fuel b div.remainder
    ((live.1, div.quotient) :: tail.1, live.2 + div.gates + 3*w + tail.2)

/-- The inactive divisor is replaced by one and the active divisor is kept.
In either case the division input stays within the fixed register width. -/
private theorem phase_fixed_safe_divisor (w : ℕ) (b : List Bool) (hw : 0 < w)
    (hb : b.length = w) :
    let u := phaseBitMux (binomialBitAny b).1 w b [true]
    u.length = w ∧ binomialBitValue u = (if binomialBitValue b = 0 then 1 else binomialBitValue b) := by
  refine ⟨phase_bit_mux_length _ _ _ _, ?_⟩
  have h1 : ([true] : List Bool).length ≤ w := by change 1 ≤ w; omega
  rw [phase_bit_mux_value _ _ _ _ hb.le h1]
  have hB := (binomial_bit_any b).1
  by_cases hz : binomialBitValue b = 0
  · have hc : (binomialBitAny b).1 = false := Bool.eq_false_iff.mpr (fun h => (hB.mp h) hz)
    simp [hc, hz, binomialBitValue]
  · simp [hB.mpr hz, hz]

/-- A full quotient array decodes to exactly the Euclidean list by reading
its active prefix. All words have width `w`. A slot uses exactly
`14*w^2+18*w` Boolean gates, including the safe-divisor multiplexer
and the original divisor test. -/
theorem phase_fixed_digits_spec (w fuel : ℕ) (a b : List Bool) (hw : 0 < w)
    (ha : a.length = w) (hb : b.length = w)
    (hf : (euclidQuotients (binomialBitValue a) (binomialBitValue b)).length ≤ fuel) :
    let r := phaseFixedDigits w fuel a b
    r.1.length = fuel ∧ (∀ d ∈ r.1, d.2.length = w) ∧
      (r.1.filterMap fun d => if d.1 then some (binomialBitValue d.2) else none) =
        euclidQuotients (binomialBitValue a) (binomialBitValue b) ∧
      r.1.map Prod.fst =
        List.replicate (euclidQuotients (binomialBitValue a) (binomialBitValue b)).length true ++
        List.replicate (fuel-(euclidQuotients (binomialBitValue a) (binomialBitValue b)).length) false ∧
      r.2 = fuel*(14*w^2+18*w) := by
  induction fuel generalizing a b with
  | zero =>
    have hz : euclidQuotients (binomialBitValue a) (binomialBitValue b) = [] :=
      List.length_eq_zero_iff.mp (by omega)
    simp [phaseFixedDigits, hz]
  | succ fuel ih =>
    let live := binomialBitAny b
    let safe := phaseBitMux live.1 w b [true]
    let div := phaseFixedDivmod w safe a
    let tail := phaseFixedDigits w fuel b div.remainder
    obtain ⟨hSafeW, hSafe⟩ := phase_fixed_safe_divisor w b hw hb
    have hSafePos : 0 < binomialBitValue safe := by
      change 0 < binomialBitValue (phaseBitMux (binomialBitAny b).1 w b [true])
      rw [hSafe]
      split <;> omega
    obtain ⟨hq, hremv, hqw, remw, _, hgate⟩ :=
      phase_fixed_divmod_spec w safe a hSafeW.le hSafePos
    change binomialBitValue div.remainder = _ at hremv
    have hflag : live.1 = true ↔ binomialBitValue b ≠ 0 := (binomial_bit_any b).1
    have htail : (euclidQuotients (binomialBitValue b) (binomialBitValue div.remainder)).length ≤ fuel := by
      rw [hremv, show binomialBitValue safe = _ from hSafe]
      by_cases hz : binomialBitValue b = 0
      · rw [ite_eq_left hz, Nat.mod_one, euclidQuotients]
        exact Nat.zero_le _
      · rw [ite_eq_right hz]
        rw [euclidQuotients_eq _ _ (Nat.pos_of_ne_zero hz), List.length_cons] at hf
        omega
    obtain ⟨hlen, hW, hlist, hflags, hcost⟩ := ih b div.remainder hb remw htail
    change (tail.1.filterMap fun d => if d.1 then some (binomialBitValue d.2) else none) =
      euclidQuotients (binomialBitValue b) (binomialBitValue div.remainder) at hlist
    let realLen := (euclidQuotients (binomialBitValue a) (binomialBitValue b)).length
    let tailLen := (euclidQuotients (binomialBitValue b) (binomialBitValue div.remainder)).length
    change tail.1.map Prod.fst = List.replicate tailLen true ++
      List.replicate (fuel-tailLen) false at hflags
    change ((live.1, div.quotient) :: tail.1).length = fuel+1 ∧
      (∀ d ∈ (live.1, div.quotient) :: tail.1, d.2.length = w) ∧
      ((live.1, div.quotient) :: tail.1).filterMap
        (fun d => if d.1 then some (binomialBitValue d.2) else none) = _ ∧
      ((live.1, div.quotient) :: tail.1).map Prod.fst =
        List.replicate realLen true ++ List.replicate (fuel+1-realLen) false ∧
      live.2 + div.gates + 3*w + tail.2 = _
    refine ⟨congrArg (· + 1) hlen, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hdt
      · exact hqw.trans ha
      · exact hW d hdt
    · by_cases hz : binomialBitValue b = 0
      · have hlive : live.1 = false := Bool.eq_false_iff.mpr (fun h => (hflag.mp h) hz)
        simp only [List.filterMap_cons, hlive, Bool.false_eq_true, ite_false, hlist]
        rw [hremv, show binomialBitValue safe = _ from hSafe, ite_eq_left hz, Nat.mod_one, hz]
        simp only [euclidQuotients]
      · have hlive : live.1 = true := hflag.mpr hz
        rw [euclidQuotients_eq _ _ (Nat.pos_of_ne_zero hz)]
        simp only [List.filterMap_cons, hlive, ite_true, hlist]
        change binomialBitValue div.quotient :: euclidQuotients (binomialBitValue b)
          (binomialBitValue div.remainder) = _
        rw [show binomialBitValue div.quotient = _ from hq, hremv,
          show binomialBitValue safe = _ from hSafe, ite_eq_right hz]
    · by_cases hz : binomialBitValue b = 0
      · have hlive : live.1 = false := Bool.eq_false_iff.mpr (fun h => (hflag.mp h) hz)
        have hrLen : realLen = 0 := by simp [realLen, hz, euclidQuotients]
        have htLen : tailLen = 0 := by
          unfold tailLen
          rw [hremv, show binomialBitValue safe = _ from hSafe, ite_eq_left hz, Nat.mod_one]
          simp [euclidQuotients]
        simp only [List.map_cons, hflags, hlive, hrLen, htLen, List.replicate_zero,
          List.nil_append, Nat.sub_zero, List.replicate_succ]
      · have hlive : live.1 = true := hflag.mpr hz
        have heLen : realLen = tailLen+1 := by
          unfold realLen tailLen
          rw [hremv, show binomialBitValue safe = _ from hSafe, ite_eq_right hz,
            euclidQuotients_eq _ _ (Nat.pos_of_ne_zero hz), List.length_cons]
        have hdiff : fuel+1-(tailLen+1) = fuel-tailLen := by omega
        simp only [List.map_cons, hflags, hlive, heLen, hdiff, List.replicate_succ,
          List.cons_append]
    · have hg : div.gates = w*(14*(w+1)) := hgate.trans (congrArg (·*(14*(w+1))) ha)
      have hlive : live.2 = w := (binomial_bit_any b).2.trans hb
      change tail.2 = fuel*(14*w^2+18*w) at hcost
      rw [hlive, hg, hcost, Nat.add_mul, one_mul]
      ring

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
