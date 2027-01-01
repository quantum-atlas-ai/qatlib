/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Work
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success by a prescribed stage and its exact probability
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


/-- Probability contribution of the accurate reports at one stage. -/
def rightMass (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ) (c : ℝ) : ℝ :=
  ∑ z, if Relative N S.card c z then atom hN S k i z else 0

/-- The event that a trigger occurs in the first m calls and gives an
estimate within the specified two-sided factor. Timeouts are excluded. -/
def byTime (N t : ℕ) (c : ℝ) (m L : ℕ) : Finset (Report L) :=
  Finset.univ.filter (fun p => p.isSome ∧ calls p ≤ m ∧
    t ≤ factor c * report N p ∧ report N p ≤ factor c * t)

variable (hN : 0 < N) (S : Finset (Fin N)) (k : ℕ) (c : ℝ)

/-- Disjoint accounting of correct stops, incorrect stops, and continuing
to the next call. -/
theorem split_stage (i : ℕ) :
    rightMass hN S k i c + reach hN S k i * mistake hN S k i c =
      reach hN S k i - reach hN S k (i+1) := by
  rw [← atom_total,rightMass,mistake,wrong,stops,Finset.filter_filter,Finset.sum_filter,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hr : ready k z <;> by_cases he : Relative N S.card c z <;>
    simp [hr,he,atom,stopped]

/-- The finite law of first exits recovers a sum of non-overlapping stage
masses. A longer timeout does not change this prefix probability. -/
theorem by_time {m L : ℕ} (hm : m ≤ L) :
    ∑ p ∈ byTime N S.card c m L, (program hN S k L).prob p =
      ∑ i ∈ Finset.range m, rightMass hN S k i c := by
  rw [byTime,Finset.sum_filter,Fintype.sum_option,Fintype.sum_sigma]
  let f i := if i < m then rightMass hN S k i c else 0
  have he : (∑ i : Fin L, f i.val) = ∑ i ∈ Finset.range m, rightMass hN S k i c := by
    rw [Fin.sum_univ_eq_sum_range f]
    refine (Finset.sum_subset (Finset.range_mono hm) ?_).symm.trans ?_
    · intro i _ hi
      exact ite_eq_right (by simpa using hi)
    · exact Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))
  rw [← he,ite_eq_right (by simp),zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ z : Fin (adaptiveGrid i.val), if (true = true ∧ i.val + 1 ≤ m ∧
    (S.card:ℝ) ≤ factor c * estimate N z ∧ estimate N z ≤ factor c * S.card)
    then atom hN S k i.val z else 0) = f i.val
  by_cases hi : i.val < m
  · simp only [f,ite_eq_left hi,rightMass,Relative,true_and,show i.val+1 ≤ m from hi]
    refine Finset.sum_congr rfl fun z _ => ?_
    split
    · exact (ite_eq_left (by assumption)).symm
    · exact (ite_eq_right (by assumption)).symm
  · simp [hi,f,show ¬ i.val+1 ≤ m from hi]

/-- The total failure budget is the surviving probability plus the
weighted sum of inaccurate exits. -/
theorem failure {m L : ℕ} (hm : m ≤ L) :
    1 - (∑ p ∈ byTime N S.card c m L, (program hN S k L).prob p) =
      reach hN S k m +
        ∑ i ∈ Finset.range m, reach hN S k i * mistake hN S k i c := by
  rw [by_time hN S k c hm]
  have h := Finset.sum_congr (s₁ := Finset.range m) rfl
    (fun i _ => split_stage hN S k c i)
  rw [Finset.sum_add_distrib,Finset.sum_range_sub',reach_first] at h
  linarith only [h]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
