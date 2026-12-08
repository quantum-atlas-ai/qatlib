/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryReturnStep

@[expose] public section

/-!
# Boundary and middle projectors isolate the exact return slices

For [AharonovEtAl2007Adiabatic], arXiv v2, §4.4.2, a bottom
second-phase particle and a top first-phase particle select the
appropriate boundary slices. The two-site tests recover the cutoffs
of the up-stage shapes.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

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

/-- A legal shape with second phase in the bottom row is a completed down sweep. -/
private theorem bottom_second_shape {n R : ℕ} {shape : Shape n R} (h : LegalShape shape)
    (i : Fin n) (c : Fin (R + 1)) (hi : i.val = n - 1) (hs : shape (i, c) = .second) :
    shape = downShape c.val n := by
  cases h with
  | downward r k _ hk =>
    obtain ⟨hc, hr⟩ := (down_second_at r k i c).mp hs
    have hn := i.isLt
    have hk' : k = n := by omega
    rw [hc, hk']
  | upward r k _ hk _ =>
    obtain ⟨_, hr⟩ := (up_second_at r k i c).mp hs
    omega
  | terminal =>
    obtain ⟨_, hr⟩ := (down_second_at R 0 i c).mp hs
    omega

/-- A legal shape with first phase in the top row starts a down sweep in that column. -/
private theorem top_first_shape {n R : ℕ} {shape : Shape n R} (h : LegalShape shape)
    (i : Fin n) (c : Fin (R + 1)) (hi : i.val = 0) (hs : shape (i, c) = .first) :
    shape = downShape c.val 0 := by
  cases h with
  | downward r k _ _ =>
    obtain ⟨hc, hr⟩ := (down_first_at r k i c).mp hs
    have hk : k = 0 := by omega
    rw [hc, hk]
  | upward r k _ _ hk =>
    obtain ⟨_, hr⟩ := (up_first_at r k i c).mp hs
    omega
  | terminal =>
    obtain ⟨hc, _⟩ := (down_first_at R 0 i c).mp hs
    rw [hc]

/-- The old-column pair identifies an up shape and its cutoff. -/
private theorem second_dead_shape {n R : ℕ} {shape : Shape n R} (h : LegalShape shape)
    (i j : Fin n) (c : Fin (R + 1)) (hij : j.val = i.val + 1)
    (hs : shape (i, c) = .second) (hd : shape (j, c) = .dead) :
    ∃ k, 1 ≤ k ∧ k < n ∧ n - k = j.val ∧ shape = upShape c.val k := by
  cases h with
  | downward r k _ _ =>
    obtain ⟨hc, _⟩ := (down_second_at r k i c).mp hs
    by_cases hj : j.val < k <;> simp [downShape, hc, hj] at hd
  | upward r k _ hk hn =>
    obtain ⟨hc, hi⟩ := (up_second_at r k i c).mp hs
    have hle : n - k ≤ j.val := by
      by_contra hj
      have hj' : j.val < n - k := by omega
      simp [upShape, hc, hj'] at hd
    refine ⟨k, hk, hn, by omega, ?_⟩
    rw [hc]
  | terminal =>
    obtain ⟨_, hi⟩ := (down_second_at R 0 i c).mp hs
    omega

/-- The receiving-column pair identifies an up shape and its cutoff. -/
private theorem unborn_first_shape {n R : ℕ} {shape : Shape n R} (h : LegalShape shape)
    (i j : Fin n) (c : Fin (R + 1)) (hij : j.val = i.val + 1)
    (hu : shape (i, c) = .unborn) (hf : shape (j, c) = .first) :
    ∃ r k, c.val = r + 1 ∧ 1 ≤ k ∧ k < n ∧ n - k = j.val ∧ shape = upShape r k := by
  cases h with
  | downward r k _ _ =>
    obtain ⟨hc, _⟩ := (down_first_at r k j c).mp hf
    by_cases hi : i.val < k <;> simp [downShape, hc, hi] at hu
  | upward r k _ hk hn =>
    obtain ⟨hc, hj⟩ := (up_first_at r k j c).mp hf
    have hi : i.val < n - k := by
      by_contra hNot
      have hl : ¬ r + 1 < r := by omega
      simp [upShape, hc, hl, hNot] at hu
    exact ⟨r, k, hc, hk, hn, by omega, rfl⟩
  | terminal =>
    obtain ⟨hc, _⟩ := (down_first_at R 0 j c).mp hf
    simp [downShape, hc] at hu

namespace ReturnStep

/-- At the first upward step, the before term is the one-site old-column second-phase projector. -/
theorem first_before_single {n R : ℕ} (s : ReturnStep n R) (h : s.count = 1) (shape : Shape n R) :
    s.BeforeTest shape ↔ shape s.fromSite = .second :=
  ⟨And.left, fun hs => ⟨hs, fun hl => (by omega : False).elim⟩⟩

/-- At the last upward step, the after term is the one-site new-column first-phase projector. -/
theorem last_after_single {n R : ℕ} (s : ReturnStep n R) (h : s.count = n) (shape : Shape n R) :
    s.AfterTest shape ↔ shape s.toSite = .first :=
  ⟨And.left, fun hs => ⟨hs, fun hu => (by omega : False).elim⟩⟩

/-- Each printed before check, including the first boundary term, selects its exact legal fiber. -/
theorem before_test_iff {n R : ℕ} (s : ReturnStep n R) (shape : Shape n R)
    (h : LegalShape shape) : s.BeforeTest shape ↔ shape = s.beforeShape := by
  constructor
  · intro hb
    by_cases hc : s.count = 1
    · have hi : s.row.val = n - 1 := by change n - s.count = n - 1; rw [hc]
      have hShape := bottom_second_shape h s.row s.round.castSucc hi hb.1
      rw [hShape]
      change downShape s.round.val n = upShape s.round.val (s.count - 1)
      rw [hc, show 1 - 1 = 0 by decide, up_zero_eq_down_full]
    · have hfirst : 1 < s.count := by have := s.countPos; omega
      have hstep := s.lower_edge hfirst
      obtain ⟨k, _, hk, hCut, hShape⟩ :=
        second_dead_shape h s.row (s.lowerSite hfirst).1 s.round.castSucc hstep.2 hb.1 (hb.2 hfirst)
      change n - k = n - s.count + 1 at hCut
      have hk' : k = s.count - 1 := by have := s.countLe; omega
      simpa only [beforeShape, Fin.val_castSucc, hk'] using hShape
  · rintro rfl
    have hpos := s.countPos
    have hmax := s.countLe
    refine ⟨(up_second_at _ _ s.row s.round.castSucc).mpr ⟨rfl, ?_⟩, ?_⟩
    · change n - s.count < n - (s.count - 1)
      omega
    · intro hfirst
      have hlow : ¬ n - s.count + 1 < n - (s.count - 1) := by omega
      simp [beforeShape, lowerSite, upShape, hlow]

/-- Each printed after check, including the last boundary term, selects its exact legal fiber. -/
theorem after_test_iff {n R : ℕ} (s : ReturnStep n R) (shape : Shape n R)
    (h : LegalShape shape) : s.AfterTest shape ↔ shape = s.afterShape := by
  constructor
  · intro ha
    by_cases hc : s.count = n
    · have hi : s.row.val = 0 := by change n - s.count = 0; simp [hc]
      have hShape := top_first_shape h s.row s.round.succ hi ha.1
      rw [hShape]
      change downShape (s.round.val + 1) 0 = upShape s.round.val s.count
      rw [hc, up_full_eq_next_down]
    · have hlast : s.count < n := by have := s.countLe; omega
      have hstep := s.upper_edge hlast
      obtain ⟨r, k, hCol, _, hk, hCut, hShape⟩ :=
        unborn_first_shape h s.upperSite.1 s.row s.round.succ hstep.2 (ha.2 hlast) ha.1
      change s.round.val + 1 = r + 1 at hCol
      change n - k = n - s.count at hCut
      have hr : r = s.round.val := by omega
      have hk' : k = s.count := by omega
      simpa only [afterShape, hr, hk'] using hShape
  · rintro rfl
    refine ⟨(up_first_at _ _ s.row s.round.succ).mpr ⟨rfl, le_rfl⟩, ?_⟩
    intro hlast
    have hu : n - s.count - 1 < n - s.count := by omega
    have hl : ¬ s.round.val + 1 < s.round.val := by omega
    simp [afterShape, upperSite, row, upShape, hu, hl]

end ReturnStep
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
