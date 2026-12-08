/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrangedCircuit

@[expose] public section

/-!
# Source coordinates of a downward propagation step

The diagonal tests of arXiv:quant-ph/0405098v2, §4.4.2, p. 26,
use the preceding row before the gate and the following row after
the gate, when those rows exist. The gate acts on the changed row
and its predecessor, as prescribed by §4.1 and Figure 3.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A downward movement in a round, including the two boundary rows. -/
structure DownwardStep (n R : ℕ) where
  /-- The column containing the downward gate. -/
  round : Fin R
  /-- The row whose phase changes, indexed from zero. -/
  row : Fin n
  /-- The source boundary terms use distinct top and bottom rows. -/
  height : 2 ≤ n

namespace DownwardStep

/-- The physical particle changing phase at this clock step. -/
def site {n R : ℕ} (s : DownwardStep n R) : Site n R := (s.row, s.round.castSucc)

/-- The previous row, used when the current row is nonfirst. -/
def prevSite {n R : ℕ} (s : DownwardStep n R) : Site n R :=
  (previousRow s.row, s.round.castSucc)

/-- The following row used in the after test, when it exists. -/
def nextSite {n R : ℕ} (s : DownwardStep n R) (h : s.row.val + 1 < n) : Site n R :=
  (⟨s.row.val + 1, h⟩, s.round.castSucc)

/-- The source before projector checks the current particle and, when present, the predecessor. -/
def BeforeTest {n R : ℕ} (s : DownwardStep n R) (w : Shape n R) : Prop :=
  w s.site = .first ∧ (0 < s.row.val → w s.prevSite = .second)

/-- The source after projector checks the current particle and, when present, its successor. -/
def AfterTest {n R : ℕ} (s : DownwardStep n R) (w : Shape n R) : Prop :=
  w s.site = .second ∧ ∀ h : s.row.val + 1 < n, w (s.nextSite h) = .first

/-- The actual time immediately before the gate. -/
def beforeTime {n R : ℕ} (s : DownwardStep n R) : Fin (clockLength n R + 1) :=
  roundTime s.round ⟨s.row.val, by have := s.row.isLt; omega⟩

/-- The actual time immediately after the gate. -/
def afterTime {n R : ℕ} (s : DownwardStep n R) : Fin (clockLength n R + 1) :=
  roundTime s.round ⟨s.row.val + 1, by have := s.row.isLt; have := s.height; omega⟩

/-- The gate has adjacent absolute time coordinates. -/
theorem after_time_succ {n R : ℕ} (s : DownwardStep n R) :
    s.afterTime.val = s.beforeTime.val + 1 := by
  change 2 * n * s.round.val + (s.row.val + 1) = 2 * n * s.round.val + s.row.val + 1
  exact (Nat.add_assoc _ _ _).symm

/-- Every downward slot starts strictly before the terminal time. -/
theorem before_time_lt {n R : ℕ} (s : DownwardStep n R) :
    s.beforeTime.val < clockLength n R := by
  have hrow := s.row.isLt
  have hmul := Nat.mul_le_mul_left (2 * n) (show s.round.val + 1 ≤ R from s.round.isLt)
  rw [Nat.mul_succ] at hmul
  change 2 * n * s.round.val + s.row.val < 2 * n * R
  omega

/-- The legal shape before the gate, with exactly the prior rows in their second phase. -/
def beforeShape {n R : ℕ} (s : DownwardStep n R) : Shape n R :=
  downShape s.round.val s.row.val

/-- The legal shape after the gate includes the newly processed row. -/
def afterShape {n R : ℕ} (s : DownwardStep n R) : Shape n R :=
  downShape s.round.val (s.row.val + 1)

/-- The source clock before the gate contains its preceding shape. -/
theorem before_time_shape {n R : ℕ} (s : DownwardStep n R) :
    clockShape s.beforeTime = s.beforeShape := by
  have hn := s.height
  unfold beforeTime
  rw [clock_shape_round (by omega)]
  exact ite_eq_left (Nat.le_of_lt s.row.isLt)

/-- The source clock after the gate contains its following shape. -/
theorem after_time_shape {n R : ℕ} (s : DownwardStep n R) :
    clockShape s.afterTime = s.afterShape := by
  have hn := s.height
  unfold afterTime
  rw [clock_shape_round (by omega)]
  exact ite_eq_left s.row.isLt

/-- The clock at the top of the gate sequence follows the exact declared logical gate. -/
theorem gate_before_time {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R) :
    C.gateMatrixAt s.beforeTime.val =
      C.roundMatrix s.round ⟨s.row.val, by have := s.row.isLt; omega⟩ := by
  have hn := s.height
  have hrow := s.row.isLt
  have hk : s.row.val < 2 * n := by omega
  rw [ArrangedCircuit.gateMatrixAt, dite_eq_left s.before_time_lt]
  change C.roundMatrix
      ⟨(2 * n * s.round.val + s.row.val) / (2 * n), _⟩
      ⟨(2 * n * s.round.val + s.row.val) % (2 * n), _⟩ = _
  have hr : (2 * n * s.round.val + s.row.val) / (2 * n) = s.round.val := by
    simp only [Nat.mul_add_div (show 0 < 2 * n by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  have hs : (2 * n * s.round.val + s.row.val) % (2 * n) = s.row.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  exact congrArg₂ C.roundMatrix (Fin.ext hr) (Fin.ext hs)

/-- Off the changed site the before and after shapes are equal. -/
theorem phase_off_site {n R : ℕ} (s : DownwardStep n R) (p : Site n R) (hp : p ≠ s.site) :
    s.afterShape p = s.beforeShape p := by
  by_cases hc : p.2.val = s.round.val
  · have hr : p.1.val ≠ s.row.val := by
      intro he
      exact hp (Prod.ext (Fin.ext he) (Fin.ext hc))
    have hcut : p.1.val < s.row.val + 1 ↔ p.1.val < s.row.val := by omega
    simp [beforeShape, afterShape, downShape, hc, hcut]
  · simp [beforeShape, afterShape, downShape, hc]

/-- The current particle advances from the first phase to the second phase. -/
theorem phase_at_site {n R : ℕ} (s : DownwardStep n R) :
    s.beforeShape s.site = .first ∧ s.afterShape s.site = .second := by
  simp [beforeShape, afterShape, site, downShape]

end DownwardStep
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
