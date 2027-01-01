/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Failure probabilities for a single call within the doubling schedule
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw


/-- Stage-wise failure budget in the k-bin window bound. -/
def penalty (k : ℕ) : ℝ := 1/(2*((k:ℝ)-1))

theorem penalty_nonneg (hk : 2 ≤ k) : 0 ≤ penalty k := by
  have h : (1:ℝ) < k := by exact_mod_cast hk
  unfold penalty
  have := sub_pos.mpr h
  positivity

theorem penalty_small (hk : 16 ≤ k) : penalty k ≤ 1/4 := by
  have hu : (16:ℝ) ≤ k := by exact_mod_cast hk
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Exit labels for which the reported count misses the relative target. -/
def wrong (N t k i : ℕ) (c : ℝ) :=
  (stops k i).filter (fun z => ¬Relative N t c z)

/-- Unconditional mass of such exits in a fresh call to stage i. -/
def mistake (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ) (c : ℝ) :=
  ∑ z ∈ wrong N S.card k i c, (stage hN S i).prob z

variable (hN : 0 < N) (S : Finset (Fin N)) (k i : ℕ) (c : ℝ)

theorem mistake_nonneg : 0 ≤ mistake hN S k i c :=
  Finset.sum_nonneg fun _ _ => (stage hN S i).nonneg _

theorem mistake_early (hk : 0 < k) :
    mistake hN S k i c ≤ signal N S.card (adaptiveGrid i) ^ 2 :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun a _ _ => (stage hN S i).nonneg a)) (early hN S k i hk)

/-- Pay the stage budget once for any event disjoint from the physical
k-bin count window. -/
theorem missed (hk : 2 ≤ k) (A : Finset (Fin (adaptiveGrid i)))
    (ha : ∀ z ∈ A, z ∉ good N S.card (adaptiveGrid i) k) :
    ∑ z ∈ A, (stage hN S i).prob z ≤ penalty k := by
  have h := wide hN S (adaptiveGrid_two i) hk
  have he := Finset.disjoint_left.mpr ha
  have hu : ∑ z ∈ A ∪ good N S.card (adaptiveGrid i) k, (stage hN S i).prob z ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
     (fun a _ _ => (stage hN S i).nonneg a)).trans_eq (stage hN S i).sum_one
  rw [Finset.sum_union he] at hu
  unfold stage at hu ⊢
  unfold penalty
  linarith only [h,hu]

/-- Bound the chance of a wrong report without any restriction on the
true count. -/
theorem mistake_le (hc : 4 ≤ c) (hk : 4*c ≤ k) :
    mistake hN S k i c ≤ penalty k := by
  have hl : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith)
  refine missed hN S k i hl _ ?_
  intro z hz hg
  obtain ⟨he,hf⟩ := Finset.mem_filter.mp hz
  exact hf (accurate hN (adaptiveGrid_pos i) hc hk hg (Finset.mem_filter.mp he).2)

/-- Beyond the fine index the continuation probability is also small. -/
theorem late (hk : 16 ≤ k)
    (hx : 8*(k:ℝ)^2 ≤ signal N S.card (adaptiveGrid i)) :
    delay hN S k i ≤ penalty k := by
  refine missed hN S k i (by omega) _ ?_
  intro z hz hg
  exact (Finset.mem_filter.mp hz).2 (fires hN (adaptiveGrid_pos i) hk hg hx)

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
