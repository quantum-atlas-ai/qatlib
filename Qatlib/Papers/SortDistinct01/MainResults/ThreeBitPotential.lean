/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SortDistinct01.MainResults.ThresholdWords
import Mathlib.Tactic

/-!
# A last-bit query separates sorted words from general nonzero words

On the three ordered inputs in [HoyerNeerbekShi2001], §3.2, the last bit is always
true. Querying it multiplies a fixed computational ket by the same phase. The sum
over all seven nonzero words used by the public real progress functional has additional
pairs; evaluating that functional requires its wider domain.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.SortDistinct01.MainResults

open Qatlib.Papers.SortDistinct01.MainResults (sortedInput firstOne_sortedInput)

open Qatlib.Papers.SortDistinct01.MainResults.OrderedSearch
open scoped BigOperators ComplexInnerProductSpace

private abbrev Words := {w : Fin 3 → Bool // w ≠ fun _ => false}

private def words : Fin 7 → Fin 3 → Bool :=
  ![![false,false,true], ![false,true,false], ![false,true,true], ![true,false,false],
    ![true,false,true], ![true,true,false], ![true,true,true]]

private def allWords (i : Fin 7) : Words :=
  ⟨words i, (by decide : ∀ j : Fin 7, words j ≠ fun _ => false) i⟩

private def wordEquiv : Fin 7 ≃ Words :=
  Equiv.ofBijective allWords (by decide)

private def cutoff : Fin 7 → Fin 3 := ![2,1,1,0,0,0,0]

private theorem first_word (i : Fin 7) : firstOne (allWords i) = (cutoff i).val := by
  have ht : ∀ j, words j (cutoff j) = true := by decide
  have hl : ∀ (j : Fin 7) (k : Fin 3), k < cutoff j → words j k = false := by decide
  apply (Nat.find_eq_iff _).2
  refine ⟨⟨(cutoff i).isLt, ht i⟩, ?_⟩
  rintro n hn ⟨hn3,h⟩
  have hf := hl i ⟨n, hn3⟩ hn
  change words i ⟨n,hn3⟩ = true at h
  simp_all

/-- The three-bit potential change caused by the last-bit phase on all nonzero words
equals twelve. Each factor is the change of the two signs' real overlap on that ket. -/
theorem all_words_last_bit_change :
    (∑ x : {w : Fin 3 → Bool // w ≠ fun _ => false},
     ∑ y : {w : Fin 3 → Bool // w ≠ fun _ => false}, orderedWeight x y *
        (if x.val 2 = y.val 2 then 0 else 2)) = 12 := by
  let f (x y : Words) := orderedWeight x y * (if x.val 2 = y.val 2 then 0 else 2)
  change (∑ x, ∑ y, f x y) = _
  rw [← Equiv.sum_comp wordEquiv (fun x => ∑ y, f x y)]
  simp_rw [← Equiv.sum_comp wordEquiv (f _)]
  change (∑ i : Fin 7, ∑ j : Fin 7, orderedWeight (allWords i) (allWords j) *
    (if words i 2 = words j 2 then 0 else 2)) = _
  simp only [orderedWeight, first_word]
  norm_num [Fin.sum_univ_succ, cutoff, words, Fin.succ]

/-- With the same query and the three legal thresholds the overlap change is zero. -/
theorem threshold_last_bit_change :
    (∑ k : Fin 3, ∑ l : Fin 3, orderedWeight (sortedInput k) (sortedInput l) *
        (if (sortedInput k).val 2 = (sortedInput l).val 2 then 0 else 2)) = 0 := by
  have ht (k : Fin 3) : (sortedInput k).val 2 = true := by
    simp [sortedInput, show k ≤ 2 by omega]
  simp [ht]

/-- The computational ket with its query register fixed at the final address. -/
def lastAddressKet : QState 1 3 := EuclideanSpace.single (0, 2) 1

private theorem sign_ket (w : Fin 3 → Bool) :
    phaseOracle (signOf w) lastAddressKet = EuclideanSpace.single (0,2) (signOf w 2) := by
  ext r
  by_cases hr : r = (0,2)
  · subst r; simp [phaseOracle,mkQ,lastAddressKet,PiLp.single_apply]
  · simp [phaseOracle,mkQ,lastAddressKet,PiLp.single_apply, hr]

/-- With identity between queries, the public progress on all nonzero words falls by
twelve after querying the final address of one shared basis ket. -/
theorem public_last_address_progress :
    orderedPotential (fun x j => if j = 0 then lastAddressKet
      else phaseOracle (signOf x.val) lastAddressKet) 0 -
    orderedPotential (fun x j => if j = 0 then lastAddressKet
      else phaseOracle (signOf x.val) lastAddressKet) 1 = 12 := by
  classical
  rw [← all_words_last_bit_change]
  simp only [orderedPotential, ite_true, Nat.one_ne_zero, ite_false, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_sub, sign_ket, sign_ket]
  congr 1
  cases hx : x.val 2 <;> cases hy : y.val 2 <;>
    norm_num [lastAddressKet, EuclideanSpace.inner_single_left, PiLp.single_apply, signOf,hx,hy]

end Qatlib.Papers.SortDistinct01.MainResults
