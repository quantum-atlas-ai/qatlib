/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ShorFactoring97.DlogGoodProb.SourceClock
public import Qatlib.Concepts.Algebraic.Fourier.PeriodSampling.DlogCRTRecovery.DlogCandidateRecoveryAnsw
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.JointDlog.JointBezoutDlogDecoder
public import Mathlib.GroupTheory.OrderOfElement
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability

@[expose] public section

/-!
# Verified discrete logarithms from Shor's Fourier clock

[Shor1997], Section 6, rounds each good readout to a modular linear equation. An extended
Euclidean fold combines the equations into a congruence of known modulus. A bounded list of lifts
is tested by exponentiation in the original group. The executable decoder takes measured pairs
and a verification budget, and accepts no exponent outside the canonical range.
-/

namespace Qatlib.Papers.ShorFactoring97.DlogCRTRecovery

open Qatlib.Concepts.PeriodSampling.DlogSamplingLaw
open Qatlib.Concepts.PeriodSampling.DlogCRTRecovery
open Qatlib.Concepts.HspRecovery.JointDlog
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Papers.ShorFactoring97.DlogGoodProb
open scoped Classical

/-- Round the scaled second coordinate by integer division, with upward ties. -/
def roundClockSecond (p q : ℕ) (d : Fin q) : ℤ :=
  (2 * (d.val : ℤ) * ((p - 1 : ℕ) : ℤ) + q) / (2 * (q : ℤ))

/-- Convert the measured pair into a modular equation with its second coordinate negated. -/
def roundedClockEquation (p q : ℕ) (z : Fin q × Fin q) :
    ZMod (p - 1) × ZMod (p - 1) :=
  ((dlogCprime p q z.1 : ZMod (p - 1)), ((-roundClockSecond p q z.2 : ℤ) : ZMod (p - 1)))

/-- On a good clock outcome the actual rounded equation has slope equal to the hidden exponent.
The rounding interval is strict because the clock exceeds the group order. -/
theorem good_clock_equation (p q r : ℕ) (hp : 3 ≤ p) (hq : p < q)
    (z : Fin q × Fin q) (hgood : dlogGoodPair p q r z.1 z.2) :
    (roundedClockEquation p q z).2 = (r : ZMod (p - 1)) * (roundedClockEquation p q z).1 := by
  obtain ⟨j, hj⟩ := hgood.1
  let m : ℤ := ((p - 1 : ℕ) : ℤ)
  let a : ℤ := dlogCprime p q z.1
  let b : ℤ := j * m - (r : ℤ) * a
  have hm : (0 : ℝ) < (m : ℝ) := by dsimp [m]; exact_mod_cast (by omega : 0 < p - 1)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hmle : (m : ℝ) < q := by dsimp [m]; exact_mod_cast (by omega : p - 1 < q)
  have hphase : ((b : ℝ) * (q : ℝ) - (z.2.val : ℝ) * (m : ℝ)) =
      -(m : ℝ) * (dlogT p q r z.1 z.2 - (j : ℝ) * q) := by
    rw [dlogT_cprime_formula p q r (by omega) z.1 z.2]
    dsimp [b, a, m]
    push_cast
    have hm' : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    field_simp [hm'.ne']
    ring
  have hbound : |(b : ℝ) * (q : ℝ) - (z.2.val : ℝ) * (m : ℝ)| < (q : ℝ) / 2 := by
    rw [hphase, abs_mul, abs_neg, abs_of_pos hm]
    exact (mul_le_mul_of_nonneg_left hj hm.le).trans_lt (by linarith)
  have hineq := abs_lt.mp hbound
  have hlo : b * (2 * (q : ℤ)) ≤ 2 * (z.2.val : ℤ) * m + (q : ℤ) := by
    exact_mod_cast (show (b : ℝ) * (2 * (q : ℝ)) ≤
      2 * (z.2.val : ℝ) * (m : ℝ) + (q : ℝ) by linarith [hineq.2])
  have hhi : 2 * (z.2.val : ℤ) * m + (q : ℤ) < (b + 1) * (2 * (q : ℤ)) := by
    exact_mod_cast (show 2 * (z.2.val : ℝ) * (m : ℝ) + (q : ℝ) <
      ((b : ℝ) + 1) * (2 * (q : ℝ)) by linarith [hineq.1])
  have hb : roundClockSecond p q z.2 = b := by
    unfold roundClockSecond
    exact le_antisymm (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul (by omega)).2 hhi))
      ((Int.le_ediv_iff_mul_le (by omega)).2 hlo)
  change ((-roundClockSecond p q z.2 : ℤ) : ZMod (p - 1)) = (r : ZMod (p - 1)) * (a : ZMod (p - 1))
  rw [hb]
  simp [b, m]

/-- Candidates from a combined equation `d · r = w`: lift `w / d` modulo `m / d`. -/
def clockLiftCandidates (m d w : ℕ) : List ℕ :=
  (List.range d).map (fun k => w / d + k * (m / d))

/-- A canonical secret belongs to the list of lifts of its combined equation. -/
theorem mem_clock_lift_candidates {m d r : ℕ}
    (hd : 0 < d) (hdiv : d ∣ m) (hr : r < m) :
    r ∈ clockLiftCandidates m d ((r * d) % m) := by
  obtain ⟨l, hl⟩ := hdiv
  have hl0 : 0 < l := by
    by_contra! h
    have : l = 0 := by omega
    simp [this] at hl
    omega
  have hk : r / l < d := (Nat.div_lt_iff_lt_mul hl0).2 (by rw [← hl]; exact hr)
  refine List.mem_map.mpr ⟨r / l, List.mem_range.mpr hk, ?_⟩
  rw [hl, Nat.mul_div_cancel_left _ hd, mul_comm r d, Nat.mul_mod_mul_left,
    Nat.mul_div_cancel_left _ hd]
  simpa only [mul_comm (r / l) l] using Nat.mod_add_div r l

/-- Verify one lifted exponent within the canonical interval. -/
def checkClockExponent (p : ℕ) (g x : ZMod p) (e : ℕ) : Bool :=
  decide (e < p - 1) && decide (g ^ e = x)

/-- Fold the rounded records and test the bounded number of lifts of the combined equation. -/
def decodeShorClock (p q maxCandidates : ℕ) [NeZero (p - 1)]
    (g x : ZMod p) (samples : List (Fin q × Fin q)) : Option ℕ :=
  let combined := (jointDlogFold (samples.map (roundedClockEquation p q))).1
  if combined.1 ≤ maxCandidates then
    (clockLiftCandidates (p - 1) combined.1 combined.2.val).find? (checkClockExponent p g x)
  else none

/-- The decoder verifies every returned exponent, irrespective of measurement quality. -/
theorem decode_shor_clock_sound (p q maxCandidates : ℕ) [NeZero (p - 1)]
    (g x : ZMod p) (samples : List (Fin q × Fin q)) {e : ℕ}
    (he : decodeShorClock p q maxCandidates g x samples = some e) :
    e < p - 1 ∧ g ^ e = x := by
  dsimp only [decodeShorClock] at he
  split at he
  · simpa [checkClockExponent] using List.find?_some he
  · contradiction

/-- The running gcd of any list of natural coefficients divides its initial value. -/
private theorem fold_gcd_dvd (xs : List ℕ) (m : ℕ) : xs.foldl Nat.gcd m ∣ m := by
  induction xs generalizing m with
  | nil => exact dvd_refl _
  | cons x xs ih => exact (ih (m.gcd x)).trans (Nat.gcd_dvd_left _ _)

/-- The decoder recovers the canonical exponent from good rounded records whenever their common
gcd fits the verification budget. -/
theorem decode_shor_clock_of_good (p q maxCandidates r : ℕ) [NeZero (p - 1)]
    (g x : ZMod p) (samples : List (Fin q × Fin q)) (hp : 3 ≤ p) (hq : p < q)
    (hr : r < p - 1) (hx : x = g ^ r) (ho : orderOf g = p - 1)
    (hgood : ∀ z ∈ samples, dlogGoodPair p q r z.1 z.2)
    (hbudget : (jointDlogFold (samples.map (roundedClockEquation p q))).1.1 ≤ maxCandidates) :
    decodeShorClock p q maxCandidates g x samples = some r := by
  let zs := samples.map (roundedClockEquation p q)
  let d := (jointDlogFold zs).1.1
  let w := (jointDlogFold zs).1.2
  have hon : ∀ z ∈ zs, z.2 = (r : ZMod (p - 1)) * z.1 := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    exact good_clock_equation p q r hp hq s (hgood s hs)
  have hfold := joint_dlog_fold_invariant_and_work (p - 1) (r : ZMod (p - 1)) zs hon
  have hd : d ∣ p - 1 := by
    change (jointDlogFold zs).1.1 ∣ p - 1
    rw [hfold.1]
    exact fold_gcd_dvd _ _
  have hd0 := Nat.pos_of_dvd_of_pos hd (by omega)
  have hw : w.val = (r * d) % (p - 1) := by
    change (jointDlogFold zs).1.2.val = _
    rw [hfold.2.1, ← Nat.cast_mul, ZMod.val_natCast]
  have hm : r ∈ clockLiftCandidates (p - 1) d w.val := by
    rw [hw]
    exact mem_clock_lift_candidates hd0 hd hr
  have hv : checkClockExponent p g x r = true := by simp [checkClockExponent, hr, hx]
  have hex := List.find?_isSome.mpr ⟨r, hm, hv⟩
  cases he : (clockLiftCandidates (p - 1) d w.val).find? (checkClockExponent p g x) with
  | none => simp [he] at hex
  | some e =>
    have hout : decodeShorClock p q maxCandidates g x samples = some e := by
      unfold decodeShorClock
      exact (ite_eq_left hbudget).trans he
    have hs := decode_shor_clock_sound p q maxCandidates g x samples hout
    have er : e = r := pow_injOn_Iio_orderOf
      (show e < orderOf g by simpa only [ho] using hs.1) (show r < orderOf g by rwa [ho]) (hs.2.trans hx)
    simpa only [er] using hout

/-- The candidate list admitted by the budget has at most that many entries. The measured
record count and the Euclidean division bound concern the exact fold used by the decoder. -/
theorem shor_clock_fold_budget (p q cap : ℕ) [NeZero (p - 1)]
    (samples : List (Fin q × Fin q)) :
    let fold := jointDlogFold (samples.map (roundedClockEquation p q))
    fold.2.1 = samples.length ∧
      fold.2.2 ≤ samples.length * (2 * (Nat.log 2 (p-1) + 1) + 2) ∧
      (if fold.1.1 ≤ cap then
        (clockLiftCandidates (p - 1) fold.1.1 fold.1.2.val).length else 0) ≤ cap := by
  have hf := jointDlogFold_work (p - 1) (samples.map (roundedClockEquation p q))
  dsimp only
  rw [List.length_map] at hf
  refine ⟨hf.2.1, hf.2.2, ?_⟩
  split
  · simpa [clockLiftCandidates] using ‹_ ≤ cap›
  · exact Nat.zero_le _

/-- With enough verification budget to cover the full group order, the single-shot source
Born law yields the canonical log with probability at least `1/480`. The smaller-budget
recovery theorem can use several good equations and their joint gcd. -/
theorem shor_clock_single_success (p t r : ℕ) [NeZero p] [NeZero (p - 1)]
    (g x : ZMod p) (hp : p.Prime) (hp3 : 3 ≤ p) (hx0 : x ≠ 0)
    (hpq : p < 2 ^ t) (hqhi : 2 ^ t < 2 * p) (hr : r < p - 1)
    (ho : orderOf g = p - 1) (hx : x = g ^ r) :
    (1 / 480 : ℝ) ≤
      MeasureProb (dlogTwoDimState p (2 ^ t) g x)
        (Finset.univ.filter fun o : Fin (2 ^ t) × Fin (2 ^ t) × ZMod p =>
          decodeShorClock p (2 ^ t) (p - 1) g x [(o.1, o.2.1)] = some r) := by
  refine (source_clock_good_mass p t r g x hp hp3 hx0 hpq hqhi ho hx).2.trans
    (measureProb_mono _ ?_)
  intro o ho'
  have hg := (Finset.mem_filter.mp ho').2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  apply decode_shor_clock_of_good p _ _ r g x _ hp3 hpq hr hx ho
  · intro z hz
    simp only [List.mem_singleton] at hz
    simpa only [hz] using hg
  · have hf := jointDlogFold_work (p - 1) ([(o.1, o.2.1)].map (roundedClockEquation p (2 ^ t)))
    rw [hf.1]
    exact Nat.le_of_dvd (by omega) (fold_gcd_dvd _ _)

end Qatlib.Papers.ShorFactoring97.DlogCRTRecovery
