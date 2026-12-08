/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardStep

@[expose] public section

/-!
# Legal shape selectors for downward propagation

The two diagonal projectors in arXiv:quant-ph/0405098v2, p. 26,
select exactly the two consecutive downward slices, including the
one-particle tests at the first and last row.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardStep

/-- A second-phase site in a down stage is above the cutoff in its active column. -/
private theorem down_second_at {n R : ℕ} (r k : ℕ) (i : Fin n) (c : Fin (R + 1)) :
    downShape r k (i, c) = .second ↔ c.val = r ∧ i.val < k := by
  by_cases he : c.val = r
  · by_cases hi : i.val < k <;> simp [downShape, he, hi]
  · by_cases hl : c.val < r <;> simp [downShape, he, hl]

/-- A first-phase site in a down stage is below the cutoff in its active column. -/
private theorem down_first_at {n R : ℕ} (r k : ℕ) (i : Fin n) (c : Fin (R + 1)) :
    downShape r k (i, c) = .first ↔ c.val = r ∧ k ≤ i.val := by
  by_cases he : c.val = r
  · by_cases hi : i.val < k
    · simp [downShape, he, hi, Nat.not_le_of_gt hi]
    · simp [downShape, he, hi, Nat.le_of_not_gt hi]
  · by_cases hl : c.val < r <;> simp [downShape, he, hl]

/-- In an up stage, second-phase sites are in the old column above its cutoff. -/
private theorem up_second_at {n R : ℕ} (r k : ℕ) (i : Fin n) (c : Fin (R + 1)) :
    upShape r k (i, c) = .second ↔ c.val = r ∧ i.val < n - k := by
  by_cases he : c.val = r
  · by_cases hi : i.val < n - k <;> simp [upShape, he, hi]
  · by_cases hl : c.val < r
    · simp [upShape, hl, he]
    · by_cases hnext : c.val = r + 1
      · have hlt : ¬ r + 1 < r := by omega
        by_cases hi : i.val < n - k <;> simp [upShape, hnext, hlt, hi]
      · simp [upShape, hl, he, hnext]

/-- In an up stage, first-phase sites are in the new column below its cutoff. -/
private theorem up_first_at {n R : ℕ} (r k : ℕ) (i : Fin n) (c : Fin (R + 1)) :
    upShape r k (i, c) = .first ↔ c.val = r + 1 ∧ n - k ≤ i.val := by
  by_cases hnext : c.val = r + 1
  · have hl : ¬ r + 1 < r := by omega
    by_cases hi : i.val < n - k
    · simp [upShape, hnext, hl, hi, Nat.not_le_of_gt hi]
    · simp [upShape, hnext, hl, hi, Nat.le_of_not_gt hi]
  · by_cases hl : c.val < r
    · simp [upShape, hl, hnext]
    · by_cases he : c.val = r
      · by_cases hi : i.val < n - k <;> simp [upShape, he, hi]
      · simp [upShape, hl, he, hnext]

/-- The first downward before projector is just the top particle's first phase. -/
theorem first_before_single {n R : ℕ} (s : DownwardStep n R) (h : s.row.val = 0) (w : Shape n R) :
    s.BeforeTest w ↔ w s.site = .first :=
  ⟨And.left, fun hp => ⟨hp, fun hpos => (by omega : False).elim⟩⟩

/-- The last downward after projector is just the bottom particle's second phase. -/
theorem last_after_single {n R : ℕ} (s : DownwardStep n R) (h : s.row.val + 1 = n) (w : Shape n R) :
    s.AfterTest w ↔ w s.site = .second :=
  ⟨And.left, fun hp => ⟨hp, fun hpos => (by omega : False).elim⟩⟩

/-- On legal geometrical words the down-stage before projector selects exactly the preceding slice. -/
theorem before_test_iff {n R : ℕ} (s : DownwardStep n R) (w : Shape n R) (hw : LegalShape w) :
    s.BeforeTest w ↔ w = s.beforeShape := by
  constructor
  · intro h
    cases hw with
    | downward r k hr hk =>
      have hsite := (down_first_at r k s.row s.round.castSucc).mp h.1
      have hle : s.row.val ≤ k := by
        by_cases hp : 0 < s.row.val
        · have habove := ((down_second_at r k (previousRow s.row) s.round.castSucc).mp (h.2 hp)).2
          change s.row.val - 1 < k at habove
          omega
        · omega
      exact congrArg₂ downShape hsite.1.symm (Nat.le_antisymm hsite.2 hle)
    | upward r k hr hk hkn =>
      have hsite := (up_first_at r k s.row s.round.castSucc).mp h.1
      have hp : 0 < s.row.val := by have := hsite.2; omega
      have habove := ((up_second_at r k (previousRow s.row) s.round.castSucc).mp (h.2 hp)).1
      have hcol := hsite.1
      omega
    | terminal =>
      have hcol := ((down_first_at R 0 s.row s.round.castSucc).mp h.1).1
      have := s.round.isLt
      change s.round.val = R at hcol
      omega
  · rintro rfl
    refine ⟨s.phase_at_site.1, fun hp => ?_⟩
    apply (down_second_at s.round.val s.row.val (previousRow s.row) s.round.castSucc).mpr
    refine ⟨rfl, ?_⟩
    change s.row.val - 1 < s.row.val
    omega

/-- On legal geometrical words the down-stage after projector selects exactly the following slice. -/
theorem after_test_iff {n R : ℕ} (s : DownwardStep n R) (w : Shape n R) (hw : LegalShape w) :
    s.AfterTest w ↔ w = s.afterShape := by
  have hrow := s.row.isLt
  constructor
  · intro h
    cases hw with
    | downward r k hr hk =>
      have hsite := (down_second_at r k s.row s.round.castSucc).mp h.1
      have hle : k ≤ s.row.val + 1 := by
        by_cases hp : s.row.val + 1 < n
        · exact ((down_first_at r k ⟨s.row.val + 1, hp⟩ s.round.castSucc).mp (h.2 hp)).2
        · omega
      exact congrArg₂ downShape hsite.1.symm (Nat.le_antisymm hle hsite.2)
    | upward r k hr hk hkn =>
      have hsite := (up_second_at r k s.row s.round.castSucc).mp h.1
      have hp : s.row.val + 1 < n := by have := hsite.2; omega
      have hbelow := ((up_first_at r k ⟨s.row.val + 1, hp⟩ s.round.castSucc).mp (h.2 hp)).1
      have hcol := hsite.1
      omega
    | terminal =>
      have hf := ((down_second_at R 0 s.row s.round.castSucc).mp h.1).2
      omega
  · rintro rfl
    refine ⟨s.phase_at_site.2, fun hp => ?_⟩
    exact (down_first_at s.round.val (s.row.val + 1) ⟨s.row.val + 1, hp⟩ s.round.castSucc).mpr
      ⟨rfl, le_rfl⟩

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardStep
