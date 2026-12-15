/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Strings.SyncWords.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Synchronizing anchor coverage and leading costs

From Definition 3.1 of [JinNogler22], a pair of equal sufficiently long
windows has a common landmark shift, or both prefixes of length `3τ-1`
have short periods. Separate coverage of the periodic case gives
Definition 4.1 for the union. The local candidate interval for k-mismatch
and the leading monomial substitutions are checked directly. The
[locked paper](https://arxiv.org/pdf/2211.15945v1) constructs randomized
landmarks and periodic anchors and implements quantum subroutines.
-/

open Qatlib.Foundations.SyncWords.Model

namespace Qatlib.Papers.SyncSets22.Coverage

variable {α : Type*} {n : ℕ}

/-- The same offset of both windows belongs to the anchor set. -/
def Anchored (C : Set ℕ) (i j d : ℕ) : Prop :=
  ∃ h : Fin d, i + h.val ∈ C ∧ j + h.val ∈ C

/-- A length-`d` common substring has aligned synchronizing anchors or
short periods in both length-`3τ-1` prefixes. -/
theorem anchored_or_periodic {word : Fin n → α} {A : Set ℕ} {τ i j d : ℕ}
    (sync : IsSynchronizing word τ A) (eq : EqualWindows word i j d)
    (hfit : 3 * τ - 1 ≤ d) :
    Anchored A i j d ∨ ShortPeriod word i τ ∧ ShortPeriod word j τ := by
  classical
  have hτ := sync.scale_pos
  have aligned (k : Fin τ) : i + k.val ∈ A ↔ j + k.val ∈ A :=
    sync.consistent _ _ (eq.subwindow (offset := k.val) (by have := k.isLt; omega))
  by_cases clear : LandmarkFree A i τ
  · have hclear : LandmarkFree A j τ := fun k hj => clear k ((aligned k).mpr hj)
    exact Or.inr ⟨(sync.dense i (by have := eq.1; omega)).mp clear,
      (sync.dense j (by have := eq.2.1; omega)).mp hclear⟩
  · have hit : ∃ k : Fin τ, i + k.val ∈ A := by
      by_contra! h
      exact clear h
    obtain ⟨k, hk⟩ := hit
    exact Or.inl ⟨⟨k.val, by have := k.isLt; omega⟩, hk, (aligned k).mp hk⟩

/-- Union coverage is sound and complete for any allowed starts if the
periodic fallback supplies aligned anchors for the periodic equal windows. -/
theorem anchor_union_decision {word : Fin n → α} {A B : Set ℕ} {τ d : ℕ}
    (left right : Set ℕ) (sync : IsSynchronizing word τ A) (hfit : 3 * τ - 1 ≤ d)
    (periodic : ∀ i ∈ left, ∀ j ∈ right, EqualWindows word i j d →
      ShortPeriod word i τ → ShortPeriod word j τ → Anchored B i j d) :
    (∃ i ∈ left, ∃ j ∈ right, EqualWindows word i j d ∧ Anchored (A ∪ B) i j d) ↔
      ∃ i ∈ left, ∃ j ∈ right, EqualWindows word i j d := by
  constructor
  · rintro ⟨i, hi, j, hj, he, _⟩
    exact ⟨i, hi, j, hj, he⟩
  · rintro ⟨i, hi, j, hj, he⟩
    refine ⟨i, hi, j, hj, he, ?_⟩
    rcases anchored_or_periodic sync he hfit with ha | ⟨hp, hq⟩
    · obtain ⟨k, hki, hkj⟩ := ha
      exact ⟨k, Or.inl hki, Or.inl hkj⟩
    · obtain ⟨k, hki, hkj⟩ := periodic i hi j hj he hp hq
      exact ⟨k, Or.inr hki, Or.inr hkj⟩

/-- Every candidate start in a block of width `⌊m/2⌋` has its full
pattern window in a text interval of length `m + ⌊m/2⌋ - 1`. -/
theorem candidate_window_fits {m start candidate : ℕ}
    (hstart : start ≤ candidate) (hstop : candidate < start + m / 2) :
    start ≤ candidate ∧ candidate + m ≤ start + (m + m / 2 - 1) :=
  ⟨hstart, by omega⟩

/-- The leading scale in Section 4.1, with `τ` proportional to `d` and
the subpolynomial factors omitted. -/
theorem lcs_leading_cost (n d : ℝ) (hn : 0 ≤ n) (hd : 0 < d) :
    (n / d) ^ (2 / 3 : ℝ) * d ^ (1 / 2 : ℝ) =
      n ^ (2 / 3 : ℝ) / d ^ (1 / 6 : ℝ) := by
  rw [Real.div_rpow hn hd.le, div_mul_eq_mul_div]
  rw [div_eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hd _))
    (ne_of_gt (Real.rpow_pos_of_pos hd _))]
  rw [mul_assoc, ← Real.rpow_add hd, show (1 / 2 : ℝ) + 1 / 6 = 2 / 3 by norm_num]

/-- The k-mismatch block-search factor transfers a local square-root
scale to the global one, with `budget` the local coefficient. -/
theorem mismatch_block_amplification (n m budget : ℝ) (hn : 0 ≤ n) (hm : 0 < m) :
    Real.sqrt (n / m) * (budget * Real.sqrt m) = budget * Real.sqrt n := by
  rw [mul_left_comm, ← Real.sqrt_mul (div_nonneg hn hm.le), div_mul_cancel₀ _ hm.ne']

end Qatlib.Papers.SyncSets22.Coverage
