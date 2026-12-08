/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationBitPrefixes
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationCandidateScan

@[expose] public section

/-!
# Fixed-shape masked candidate generation

[Kitaev1995], Theorem 1. Every scheduled quotient prefix is evaluated.
The Euclidean nonzero flags select the real candidates and replace the
remaining ones by the rejected rational zero using Boolean multiplexers.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Replaces one disabled candidate by the bit registers for `0/1`
using two multiplexers. -/
def phaseMaskCandidate (w : ℕ) (active : Bool) (c : List Bool × List Bool) : List Bool × List Bool :=
  (phaseBitMux active w c.1 [], phaseBitMux active w c.2 [true])

/-- Produces one candidate for every quotient slot, plus the empty prefix.
Each flag serves as the selector for the prefix ending at that slot. -/
def phaseFixedCandidates (w : ℕ) (slots : List (Bool × List Bool)) :
    List (List Bool × List Bool) × ℕ :=
  let cs := phaseBitPrefixes w (slots.map Prod.snd)
  (List.zipWith (phaseMaskCandidate w) (true :: slots.map Prod.fst) cs.1,
    cs.2 + 6*w*(slots.length+1))

/-- Filtering an array with a contiguous active prefix reads exactly the
value of each digit in that prefix. -/
theorem phase_active_slot_values (slots : List (Bool × List Bool)) (m : ℕ)
    (hflags : slots.map Prod.fst = List.replicate m true ++ List.replicate (slots.length-m) false) :
    (slots.filterMap fun d => if d.1 then some (binomialBitValue d.2) else none) =
      ((slots.take m).map Prod.snd).map binomialBitValue := by
  have hp : (slots.take m).map Prod.fst = List.replicate m true := by
    rw [List.map_take, hflags]
    simpa only [List.length_replicate] using
      (List.take_append_length (l₁ := List.replicate m true)
        (l₂ := List.replicate (slots.length-m) false))
  have ht : (slots.drop m).map Prod.fst = List.replicate (slots.length-m) false := by
    rw [List.map_drop, hflags]
    simpa only [List.length_replicate] using
      (List.drop_append_length (l₁ := List.replicate m true)
        (l₂ := List.replicate (slots.length-m) false))
  let read : Bool × List Bool → Option ℕ := fun d =>
    if d.1 then some (binomialBitValue d.2) else none
  have hpre : (slots.take m).filterMap read = (slots.take m).map (fun d => binomialBitValue d.2) := by
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro d hd
    have hm : d.1 ∈ (slots.take m).map Prod.fst := List.mem_map_of_mem hd
    rw [hp] at hm
    simp [read, (List.mem_replicate.mp hm).2]
  have htail : (slots.drop m).filterMap read = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro d hd
    have hm : d.1 ∈ (slots.drop m).map Prod.fst := List.mem_map_of_mem hd
    rw [ht] at hm
    simp [read, (List.mem_replicate.mp hm).2]
  calc
    slots.filterMap read = ((slots.take m) ++ slots.drop m).filterMap read := by
      rw [List.take_append_drop]
    _ = _ := by rw [List.filterMap_append, hpre, htail, List.append_nil, List.map_map]; rfl

/-- Taking the candidate list through prefix `m` needs only the first
`m` quotient words. -/
private theorem phase_prefix_take (w m : ℕ) (ds : List (List Bool)) (hm : m ≤ ds.length) :
    ((phaseBitPrefixes w ds).1.take (m+1)) = (phaseBitPrefixes w (ds.take m)).1 := by
  simp only [phaseBitPrefixes, List.map_map, ← List.map_take, List.take_range, List.length_take,
    min_eq_left hm, min_eq_left (Nat.add_le_add_right hm 1), Function.comp_def]
  apply List.map_congr_left
  intro j hj
  rw [List.take_take, min_eq_left (by exact Nat.lt_succ_iff.mp (List.mem_range.mp hj))]

/-- Each candidate's two registers have the specified bit capacity, even
if a padded suffix does not encode a valid continued fraction. -/
private theorem phase_prefix_width (w : ℕ) (ds : List (List Bool))
    (hd : ∀ d ∈ ds, d.length ≤ w) :
    ∀ c ∈ (phaseBitPrefixes w ds).1, c.1.length ≤ w ∧ c.2.length ≤ w := by
  intro c hc
  simp only [phaseBitPrefixes, List.map_map, Function.comp_def] at hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hp, hq, _⟩ := bit_continuant_cost w (ds.take j) (fun d h => hd d (List.mem_of_mem_take h))
  exact ⟨hq, hp⟩

/-- Masking preserves an active candidate's numerical registers, and
produces the canonical zero pair when the flag is false. -/
private theorem phase_mask_candidate_value (w : ℕ) (b : Bool) (c : List Bool × List Bool)
    (hw : 0 < w) (hp : c.1.length ≤ w) (hq : c.2.length ≤ w) :
    binomialBitValue (phaseMaskCandidate w b c).1 = (if b then binomialBitValue c.1 else 0) ∧
      binomialBitValue (phaseMaskCandidate w b c).2 = (if b then binomialBitValue c.2 else 1) := by
  have hone : ([true] : List Bool).length ≤ w := by change 1 ≤ w; omega
  constructor
  · simpa only [phaseMaskCandidate, binomialBitValue] using phase_bit_mux_value b w c.1 [] hp (by simp)
  · have ho : binomialBitValue [true] = 1 := by decide
    simpa only [phaseMaskCandidate, ho] using phase_bit_mux_value b w c.2 [true] hq hone

/-- The first candidate always occupies a slot, and masking uses six
Boolean gates per bit of each scheduled pair on top of its prefix work. -/
theorem phase_fixed_candidates_cost (w : ℕ) (slots : List (Bool × List Bool))
    (hd : ∀ d ∈ slots, d.2.length ≤ w) :
    (phaseFixedCandidates w slots).1.length = slots.length+1 ∧
      (phaseFixedCandidates w slots).2 ≤
        (slots.length+1)*slots.length*(11*w^2+15*w) + 6*w*(slots.length+1) := by
  have hcost := phase_bit_prefix_cost w (slots.map Prod.snd) (by
    intro d hd'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd'
    exact hd c hc)
  simp only [List.length_map] at hcost
  constructor
  · simp [phaseFixedCandidates, phase_bit_prefix_count]
  · exact Nat.add_le_add_right hcost _

/-- A matched list of constant flags applies that mask to the entire
candidate list. -/
private theorem phase_zip_const {α β : Type} (f : Bool → α → β) (flag : Bool) (xs : List α) :
    List.zipWith f (List.replicate xs.length flag) xs = xs.map (f flag) := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

/-- The fixed candidate array reads as the real continued fraction
prefixes followed by zero dummies. Every output has the size, positivity
and coprimality needed by the existing rational-window Boolean scan. -/
theorem phase_fixed_candidates_spec (w k m : ℕ) (slots : List (Bool × List Bool))
    (hk : 0 < k) (hkw : k*(slots.length+1) ≤ w) (hm : m ≤ slots.length)
    (hflags : slots.map Prod.fst = List.replicate m true ++ List.replicate (slots.length-m) false)
    (hd : ∀ d ∈ slots, d.2.length ≤ w)
    (hreal : ∀ d ∈ slots.take m, 0 < binomialBitValue d.2 ∧ binomialBitValue d.2 < 2^k) :
    let out := (phaseFixedCandidates w slots).1
    out.map phasePairValue = (List.range (m+1)).map
      (fun j => cfValue (0 :: ((slots.take m).map (fun d => binomialBitValue d.2)).take j)) ++
        List.replicate (slots.length-m) 0 ∧
      (∀ c ∈ out, c.1.length ≤ w ∧ c.2.length ≤ w ∧
        0 < binomialBitValue c.2 ∧ Nat.Coprime (binomialBitValue c.1) (binomialBitValue c.2)) := by
  let ds := slots.map Prod.snd
  let cs := (phaseBitPrefixes w ds).1
  let real := cs.take (m+1)
  let dead := cs.drop (m+1)
  have hw : 0 < w := (Nat.mul_pos hk (by omega)).trans_le hkw
  have hdslen : ds.length = slots.length := List.length_map ..
  have hcslen : cs.length = slots.length+1 := (phase_bit_prefix_count w ds).trans (by rw [hdslen])
  have hlenR : real.length = m+1 := by
    change (cs.take (m+1)).length = _
    rw [List.length_take, hcslen, min_eq_left (by omega)]
  have hlenD : dead.length = slots.length-m := by
    change (cs.drop (m+1)).length = _
    rw [List.length_drop, hcslen]
    omega
  have hsplit : (phaseFixedCandidates w slots).1 =
      real.map (phaseMaskCandidate w true) ++ dead.map (phaseMaskCandidate w false) := by
    change List.zipWith (phaseMaskCandidate w) (true :: slots.map Prod.fst) cs = _
    rw [hflags, ← List.cons_append, ← List.replicate_succ, ← hlenR, ← hlenD,
      ← show real ++ dead = cs from List.take_append_drop _ _, List.zipWith_append (by simp),
      phase_zip_const, phase_zip_const]
  have hwidth : ∀ c ∈ cs, c.1.length ≤ w ∧ c.2.length ≤ w := phase_prefix_width w ds (by
    intro d hm'
    change d ∈ slots.map Prod.snd at hm'
    obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp hm'
    exact hd slot hs)
  have hrealEq : real = (phaseBitPrefixes w (ds.take m)).1 :=
    phase_prefix_take w m ds (by rw [hdslen]; exact hm)
  have hrLen : (ds.take m).length = m := by rw [List.length_take, hdslen, min_eq_left hm]
  have hwd : k*((ds.take m).length+1) ≤ w := by
    rw [hrLen]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _)).trans hkw
  have hrs : ∀ d ∈ ds.take m, d.length ≤ w ∧ 0 < binomialBitValue d ∧ binomialBitValue d < 2^k := by
    intro d hd'
    change d ∈ (slots.map Prod.snd).take m at hd'
    rw [← List.map_take] at hd'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd'
    exact ⟨hd b (List.mem_of_mem_take hb), hreal b hb⟩
  obtain ⟨hval, hrSpec⟩ := phase_bit_prefix_spec w k (ds.take m) hk hwd hrs
  rw [← hrealEq, hrLen] at hval
  rw [← hrealEq] at hrSpec
  have hraw : (ds.take m).map binomialBitValue = (slots.take m).map (fun d => binomialBitValue d.2) := by
    change ((slots.map Prod.snd).take m).map binomialBitValue = _
    rw [← List.map_take, List.map_map]
    rfl
  rw [hraw] at hval
  have hmval (b : Bool) (c : List Bool × List Bool) (hc : c ∈ cs) :=
    phase_mask_candidate_value w b c hw (hwidth c hc).1 (hwidth c hc).2
  change (phaseFixedCandidates w slots).1.map phasePairValue = _ ∧ _
  rw [hsplit]
  constructor
  · have hR : (real.map (phaseMaskCandidate w true)).map phasePairValue = real.map phasePairValue := by
      simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro c hc
      obtain ⟨hp, hq⟩ := hmval true c (List.mem_of_mem_take hc)
      simp only [ite_true] at hp hq
      simp only [phasePairValue, hp, hq]
    have hD : (dead.map (phaseMaskCandidate w false)).map phasePairValue =
        List.replicate (slots.length-m) 0 := by
      rw [← hlenD, List.map_map]
      apply List.map_eq_replicate_iff.mpr
      intro c hc
      obtain ⟨hp, hq⟩ := hmval false c (List.mem_of_mem_drop hc)
      simp only [Bool.false_eq_true, ite_false] at hp hq
      simp [phasePairValue, hp, hq]
    rw [List.map_append, hR, hD, hval]
  · intro c hc
    have hf (b : Bool) (a : List Bool × List Bool)
        (ha : 0 < binomialBitValue (phaseMaskCandidate w b a).2 ∧
          Nat.Coprime (binomialBitValue (phaseMaskCandidate w b a).1)
            (binomialBitValue (phaseMaskCandidate w b a).2)) :
        (phaseMaskCandidate w b a).1.length ≤ w ∧ (phaseMaskCandidate w b a).2.length ≤ w ∧
          0 < binomialBitValue (phaseMaskCandidate w b a).2 ∧
          Nat.Coprime (binomialBitValue (phaseMaskCandidate w b a).1)
            (binomialBitValue (phaseMaskCandidate w b a).2) := by
      exact ⟨(phase_bit_mux_length ..).le, (phase_bit_mux_length ..).le, ha⟩
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      apply hf
      obtain ⟨hp, hq⟩ := hmval true a (List.mem_of_mem_take ha)
      simp only [ite_true] at hp hq
      rw [hp, hq]
      exact (hrSpec a ha).2.2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      apply hf
      obtain ⟨hp, hq⟩ := hmval false a (List.mem_of_mem_drop ha)
      simp only [Bool.false_eq_true, ite_false] at hp hq
      rw [hp, hq]
      decide

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
