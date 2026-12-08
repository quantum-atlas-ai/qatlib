/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationContinuants
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

/-!
# Bit evaluation of all permutation phase prefixes

Theorem 1 in [Kitaev1995] evaluates the candidates obtained from the
measured Euclidean quotient prefixes. This implementation evaluates each
prefix independently with fixed-width arithmetic.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Evaluates the numerator and denominator registers for every candidate.
Reversing the register order implements the leading zero quotient. -/
def phaseBitPrefixes (w : ℕ) (ds : List (List Bool)) : List (List Bool × List Bool) × ℕ :=
  let es := (List.range (ds.length+1)).map fun j => bitContinuant w (ds.take j)
  (es.map fun e => e.1.swap, (es.map Prod.snd).sum)

/-- The scan runs on exactly one more candidate than there are digits. -/
theorem phase_bit_prefix_count (w : ℕ) (ds : List (List Bool)) :
    (phaseBitPrefixes w ds).1.length = ds.length+1 := by
  simp [phaseBitPrefixes]

/-- The bits of a candidate can be interpreted as a rational phase. -/
def phasePairValue (c : List Bool × List Bool) : ℚ :=
  (binomialBitValue c.1 : ℚ) / binomialBitValue c.2

/-- The candidate bits denote the source continued fraction prefixes. Each
pair is coprime and fits in the shared output width. -/
theorem phase_bit_prefix_spec (w k : ℕ) (ds : List (List Bool)) (hk : 0 < k)
    (hw : k*(ds.length+1) ≤ w)
    (hds : ∀ d ∈ ds, d.length ≤ w ∧ 0 < binomialBitValue d ∧ binomialBitValue d < 2^k) :
    let cs := (phaseBitPrefixes w ds).1
    cs.map phasePairValue =
      (List.range (ds.length+1)).map (fun j => cfValue (0 :: (ds.map binomialBitValue).take j)) ∧
      (∀ c ∈ cs, c.1.length ≤ w ∧ c.2.length ≤ w ∧
        0 < binomialBitValue c.2 ∧ Nat.Coprime (binomialBitValue c.1) (binomialBitValue c.2)) := by
  have hj (j : ℕ) : (ds.take j).length ≤ ds.length := by simp [List.length_take]
  have hm (j : ℕ) (d : List Bool) (hd : d ∈ ds.take j) := hds d (List.mem_of_mem_take hd)
  have hpair (j : ℕ) :
      let c := (bitContinuant w (ds.take j)).1.swap
      phasePairValue c = cfValue (0 :: (ds.map binomialBitValue).take j) ∧
        c.1.length ≤ w ∧ c.2.length ≤ w ∧ 0 < binomialBitValue c.2 ∧
          Nat.Coprime (binomialBitValue c.1) (binomialBitValue c.2) := by
    have hsize : k*((ds.take j).length+1) ≤ w :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hj j) _)).trans hw
    obtain ⟨hp, hq⟩ := bit_continuant_correct w k (ds.take j) hk hsize
      (fun d hd => (hm j d hd).2.2)
    obtain ⟨hpw, hqw, _⟩ := bit_continuant_cost w (ds.take j) (fun d hd => (hm j d hd).1)
    have hpos : ∀ d ∈ (ds.take j).map binomialBitValue, 0 < d := by
      intro _ hd
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
      exact (hm j b hb).2.1
    obtain ⟨hden, hcop, _⟩ := phase_continuant_spec _ hpos
    refine ⟨?_, hqw, hpw, hp.symm ▸ hden, hq.symm ▸ hp.symm ▸ hcop.symm⟩
    unfold phasePairValue
    simp only [Prod.fst_swap, Prod.snd_swap, hp, hq]
    simpa only [List.map_take] using (phase_continuant_phase _ hpos).symm
  dsimp only [phaseBitPrefixes]
  simp only [List.map_map, Function.comp_def]
  refine ⟨List.map_congr_left fun j _ => (hpair j).1, ?_⟩
  intro c hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
  exact (hpair j).2

/-- Recomputing all independent prefixes uses at most the number of
prefixes times the cost of evaluating the full list. -/
theorem phase_bit_prefix_cost (w : ℕ) (ds : List (List Bool))
    (hds : ∀ d ∈ ds, d.length ≤ w) :
    (phaseBitPrefixes w ds).2 ≤ (ds.length+1)*ds.length*(11*w^2+15*w) := by
  unfold phaseBitPrefixes
  simp only [List.map_map, Function.comp_def]
  have hg := List.sum_le_length_nsmul
    ((List.range (ds.length+1)).map (fun j => (bitContinuant w (ds.take j)).2))
    (ds.length*(11*w^2+15*w)) (by
      intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      have hr := (bit_continuant_cost w (ds.take j) (fun d hd => hds d (List.mem_of_mem_take hd))).2.2
      have hl : (ds.take j).length ≤ ds.length := by simp [List.length_take]
      exact hr.trans (Nat.mul_le_mul_right _ hl))
  simpa only [List.length_map, List.length_range, Nat.nsmul_eq_mul, mul_assoc] using hg

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
