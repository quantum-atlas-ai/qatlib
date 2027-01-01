/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Classical probes along the all-miss transcript
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Probes

open scoped Classical
open Finset

variable {N P Q k t : ℕ}


/-- A classical strategy with its randomness fixed is followed along a
sequence of identical negative replies. This determines its next index
at every step up to the first hit. -/
def seen (u : ℕ → Fin N) (n : ℕ) := (range n).image u

/-- The number of verified probes through the first success, truncated
at N. Truncation only weakens lower bounds when a strategy repeats. -/
def probes (u : ℕ → Fin N) (A : Finset (Fin N)) :=
  ∑ k ∈ range N, if Disjoint A (seen u k) then (1:ℕ) else 0

/-- All target sets of the specified cardinality. -/
def tables (N t : ℕ) := powersetCard t (univ : Finset (Fin N))

theorem count (N t : ℕ) : (tables N t).card = N.choose t := by
  simp [tables,card_powersetCard]

theorem seen_le (u : ℕ → Fin N) (k : ℕ) : (seen u k).card ≤ k :=
  card_image_le.trans_eq (card_range k)

theorem grow (u : ℕ → Fin N) {j k : ℕ} (h : j ≤ k) : seen u j ⊆ seen u k :=
  image_mono u (range_mono h)

theorem lower (u : ℕ → Fin N) (A : Finset (Fin N)) (hk : k < N)
    (h : Disjoint A (seen u k)) : k+1 ≤ probes u A := by
  let c := fun j => if Disjoint A (seen u j) then (1:ℕ) else 0
  have he : ∑ j ∈ range (k+1), c j = k+1 := by
    rw [sum_congr rfl (g := fun _ => (1:ℕ)) (fun j hj => ?_)]
    · simp
    exact ite_eq_left (h.mono_right (grow u (Nat.le_of_lt_succ (mem_range.mp hj))))
  exact he.ge.trans (sum_le_sum_of_subset (range_mono hk))

theorem upper (u : ℕ → Fin N) (A : Finset (Fin N))
    (h : ¬Disjoint A (seen u k)) : probes u A ≤ k := by
  calc
    _ ≤ ∑ j ∈ range N, if j ∈ range k then (1:ℕ) else 0 := by
      apply sum_le_sum
      intro j _
      by_cases he : j ∈ range k
      · rw [ite_eq_left he]
        split <;> simp
      · have h' : ¬Disjoint A (seen u j) := fun ha =>
          h (ha.mono_right (grow u (le_of_not_gt (fun hl => he (mem_range.mpr hl)))))
        rw [ite_eq_right h',ite_eq_right he]
    _ ≤ k := by
      rw [← sum_filter]
      simpa using card_le_card (show (range N).filter (· ∈ range k) ⊆ range k from
        fun i hi => (mem_filter.mp hi).2)

/-- For any tape of coins the adversary can hide t hits outside the
first N-t probes, forcing at least N-t+1 reads before a verified hit. -/
theorem worst (u : ℕ → Fin N) (ht : 0 < t) (hn : t ≤ N) :
    ∃ A ∈ tables N t, N-t+1 ≤ probes u A := by
  let S := seen u (N-t)
  have hc : t ≤ Sᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have hu : S.card ≤ N-t := seen_le _ _
    omega
  obtain ⟨A,hA,he⟩ := exists_subset_card_eq hc
  refine ⟨A,mem_powersetCard.mpr ⟨subset_univ _,he⟩,lower u A (by omega) ?_⟩
  exact disjoint_left.mpr fun i hi => mem_compl.mp (hA hi)

end Qatlib.Papers.QSearchBoyer98.MainResults.Probes
