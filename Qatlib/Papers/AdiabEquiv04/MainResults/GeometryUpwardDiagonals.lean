/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockRules

@[expose] public section

/-!
# The geometrical-clock tests of a middle return step

[AharonovEtAl2007Adiabatic], arXiv v2, §4.4.2, uses two vertical
diagonal checks for the interior step of the upward sweep. Restricted
to legal shapes, the checks pick out the preceding and following
shape, respectively.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The interior return step of a round, counted from its bottom movement. -/
structure InteriorUpward (n R : ℕ) where
  /-- The outgoing column's round. -/
  round : Fin R
  /-- The one-based number of rows that will have moved after this step. -/
  count : ℕ
  /-- The previous lower row exists and has already moved. -/
  moreThanFirst : 1 < count
  /-- There is a row above the moved row. -/
  beforeLast : count < n

namespace InteriorUpward

/-- The zero-based row moved by this operator. -/
def row {n R : ℕ} (step : InteriorUpward n R) : Fin n :=
  ⟨n - step.count, by have := step.moreThanFirst; have := step.beforeLast; omega⟩

/-- The row immediately above the moved row. -/
def above {n R : ℕ} (step : InteriorUpward n R) : Fin n :=
  ⟨step.row.val - 1, (Nat.sub_le _ _).trans_lt step.row.isLt⟩

/-- The row immediately below the moved row. -/
def below {n R : ℕ} (step : InteriorUpward n R) : Fin n :=
  ⟨step.row.val + 1, by
    have := step.moreThanFirst
    have := step.beforeLast
    change n - step.count + 1 < n
    omega⟩

/-- The shape immediately before the interior movement. -/
def beforeShape {n R : ℕ} (step : InteriorUpward n R) : Shape n R :=
  upShape step.round.val (step.count - 1)

/-- The shape immediately after the interior movement. -/
def afterShape {n R : ℕ} (step : InteriorUpward n R) : Shape n R :=
  upShape step.round.val step.count

/-- The old-column diagonal test is second phase immediately above dead. -/
def BeforeTest {n R : ℕ} (step : InteriorUpward n R) (s : Shape n R) : Prop :=
  s (step.row, step.round.castSucc) = .second ∧ s (step.below, step.round.castSucc) = .dead

/-- The new-column diagonal test is unborn immediately above first phase. -/
def AfterTest {n R : ℕ} (step : InteriorUpward n R) (s : Shape n R) : Prop :=
  s (step.above, step.round.succ) = .unborn ∧ s (step.row, step.round.succ) = .first

/-- A preceding interior movement shape is legal. -/
theorem before_legal {n R : ℕ} (step : InteriorUpward n R) : LegalShape step.beforeShape :=
  LegalShape.upward _ _ step.round.isLt
    (by have := step.moreThanFirst; omega) (by have := step.beforeLast; omega)

/-- A following interior movement shape is legal. -/
theorem after_legal {n R : ℕ} (step : InteriorUpward n R) : LegalShape step.afterShape :=
  LegalShape.upward _ _ step.round.isLt (by have := step.moreThanFirst; omega) step.beforeLast

/-- The old and new tests use the two intended consecutive row pairs. -/
theorem diagonal_edges {n R : ℕ} (step : InteriorUpward n R) :
    VerticalNeighbor (step.row, step.round.castSucc) (step.below, step.round.castSucc) ∧
      VerticalNeighbor (step.above, step.round.succ) (step.row, step.round.succ) := by
  refine ⟨⟨rfl, rfl⟩, rfl, ?_⟩
  have h : step.row.val > 0 := by
    have := step.beforeLast
    change 0 < n - step.count
    omega
  change step.row.val = step.row.val - 1 + 1
  omega

/-- In a down stage, a second-phase site cannot have a dead site in the same column. -/
private theorem no_down_second_dead {n R : ℕ} (r k : ℕ) (a b : Fin n) (c : Fin (R + 1))
    (hs : downShape r k (a, c) = .second) (hd : downShape r k (b, c) = .dead) : False := by
  have hc : c.val = r := by
    by_contra he
    by_cases hl : c.val < r
    · simp [downShape, hl] at hs
    · simp [downShape, hl, he] at hs
  by_cases hb : b.val < k <;> simp [downShape, hc, hb] at hd

/-- In a down stage, a first-phase site cannot have an unborn site in the same column. -/
private theorem no_down_unborn_first {n R : ℕ} (r k : ℕ) (a b : Fin n) (c : Fin (R + 1))
    (hu : downShape r k (a, c) = .unborn) (hf : downShape r k (b, c) = .first) : False := by
  have hc : c.val = r := by
    by_contra he
    by_cases hl : c.val < r
    · simp [downShape, hl] at hf
    · simp [downShape, hl, he] at hf
  by_cases ha : a.val < k <;> simp [downShape, hc, ha] at hu

/-- A second-above-dead pair pins the old column and cutoff of an up stage. -/
private theorem up_second_dead_cut {n R : ℕ} (r k : ℕ) (a b : Fin n) (c : Fin (R + 1))
    (hab : b.val = a.val + 1)
    (hs : upShape r k (a, c) = .second) (hd : upShape r k (b, c) = .dead) :
    c.val = r ∧ n - k = b.val := by
  have hc : c.val = r := by
    by_contra he
    by_cases hl : c.val < r
    · simp [upShape, hl] at hs
    · by_cases hq : c.val = r + 1
      · have hlt : ¬ r + 1 < r := by omega
        by_cases ha : a.val < n - k <;> simp [upShape, hq, ha, hlt] at hs
      · simp [upShape, hl, he, hq] at hs
  refine ⟨hc, ?_⟩
  simp only [upShape, hc, Nat.lt_irrefl, ite_false, ite_true] at hs hd
  by_cases ha : a.val < n - k
  · by_cases hb : b.val < n - k
    · simp [hb] at hd
    · omega
  · simp [ha] at hs

/-- An unborn-above-first pair pins the new column and cutoff of an up stage. -/
private theorem up_unborn_first_cut {n R : ℕ} (r k : ℕ) (a b : Fin n) (c : Fin (R + 1))
    (hab : b.val = a.val + 1)
    (hu : upShape r k (a, c) = .unborn) (hf : upShape r k (b, c) = .first) :
    c.val = r + 1 ∧ n - k = b.val := by
  have hc : c.val = r + 1 := by
    by_contra he
    by_cases hl : c.val < r
    · simp [upShape, hl] at hf
    · by_cases hq : c.val = r
      · by_cases hb : b.val < n - k <;> simp [upShape, hq, hb] at hf
      · simp [upShape, hl, hq, he] at hf
  refine ⟨hc, ?_⟩
  have hlt : ¬ r + 1 < r := by omega
  have hne : r + 1 ≠ r := by omega
  simp only [upShape, hc, hlt, hne, ite_false, ite_true] at hu hf
  by_cases ha : a.val < n - k
  · by_cases hb : b.val < n - k
    · simp [hb] at hf
    · omega
  · simp [ha] at hu

/-- On the legal space, the old-column projector picks out exactly the preceding shape. -/
theorem before_test_iff {n R : ℕ} (step : InteriorUpward n R) (shape : Shape n R)
    (h : LegalShape shape) : step.BeforeTest shape ↔ shape = step.beforeShape := by
  constructor
  · rintro ⟨hs, hd⟩
    cases h with
    | downward r k _ _ => exact (no_down_second_dead r k _ _ _ hs hd).elim
    | terminal => exact (no_down_second_dead R 0 _ _ _ hs hd).elim
    | upward r k _ _ hk =>
      obtain ⟨hr, hc⟩ := up_second_dead_cut r k _ _ _ step.diagonal_edges.1.2 hs hd
      change step.round.val = r at hr
      change n - k = n - step.count + 1 at hc
      have hk' : k = step.count - 1 := by
        have := step.moreThanFirst
        have := step.beforeLast
        omega
      rw [beforeShape, hr, hk']
  · rintro rfl
    have hstep := step.moreThanFirst
    have hlast := step.beforeLast
    have hrow : n - step.count < n - (step.count - 1) := by omega
    have hbelow : ¬ n - step.count + 1 < n - (step.count - 1) := by omega
    exact ⟨by simp [beforeShape, upShape, row, hrow], by simp [beforeShape, upShape, below, row, hbelow]⟩

/-- On the legal space, the new-column projector picks out exactly the following shape. -/
theorem after_test_iff {n R : ℕ} (step : InteriorUpward n R) (shape : Shape n R)
    (h : LegalShape shape) : step.AfterTest shape ↔ shape = step.afterShape := by
  constructor
  · rintro ⟨hu, hf⟩
    cases h with
    | downward r k _ _ => exact (no_down_unborn_first r k _ _ _ hu hf).elim
    | terminal => exact (no_down_unborn_first R 0 _ _ _ hu hf).elim
    | upward r k _ _ hk =>
      obtain ⟨hr, hc⟩ := up_unborn_first_cut r k _ _ _ step.diagonal_edges.2.2 hu hf
      change step.round.val + 1 = r + 1 at hr
      change n - k = n - step.count at hc
      have hr' : step.round.val = r := by omega
      have hk' : k = step.count := by have := step.beforeLast; omega
      rw [afterShape, hr', hk']
  · rintro rfl
    have hlast := step.beforeLast
    have hrow : n - step.count - 1 < n - step.count := by omega
    have hr : ¬ step.round.val + 1 < step.round.val := by omega
    exact ⟨by simp [afterShape, upShape, above, row, hrow, hr],
      by simp [afterShape, upShape, row, hr]⟩

end InteriorUpward
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
