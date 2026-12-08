/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Max
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockRules

@[expose] public section

/-!
# Three single-site boundary tests for the geometrical-clock table

The three corner exclusions below supplement Table 1 of
[AharonovEtAl2007Adiabatic], arXiv v2, §4.4.1. The printed vertical
rules propagate them to the outside columns of each row. The printed
horizontal rules then give a unique active site in every row.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The proposed single-site exclusions are unborn at top left, dead at bottom right,
and second at top right. -/
def CornerRules {n R : ℕ} (hn : 0 < n) (shape : Shape n R) : Prop :=
  shape (⟨0, hn⟩, 0) ≠ .unborn ∧
  shape (⟨n - 1, by omega⟩, Fin.last R) ≠ .dead ∧
  shape (⟨0, hn⟩, Fin.last R) ≠ .second

/-- An implication on consecutive finite indices propagates to every later index. -/
theorem fin_chain_forward {m : ℕ} {P : Fin m → Prop}
    (step : ∀ a b, b.val = a.val + 1 → P a → P b)
    (i j : Fin m) (hij : i.val ≤ j.val) (hi : P i) : P j := by
  have go (k : ℕ) (hk : k < m) (hik : i.val ≤ k) : P ⟨k, hk⟩ := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases he : k = i.val
      · have hFin : (⟨k, hk⟩ : Fin m) = i := Fin.ext he
        rw [hFin]
        exact hi
      · have hPrev : k - 1 < k := by omega
        have hp : k - 1 < m := hPrev.trans hk
        exact step ⟨k - 1, hp⟩ ⟨k, hk⟩ (by change k = k - 1 + 1; omega)
          (ih (k - 1) hPrev hp (by omega))
  exact go j.val j.isLt hij

/-- An implication on consecutive finite indices propagates to every earlier index. -/
private theorem fin_chain_backward {m : ℕ} {P : Fin m → Prop}
    (step : ∀ a b, b.val = a.val + 1 → P b → P a)
    (i j : Fin m) (hij : i.val ≤ j.val) (hj : P j) : P i := by
  let Q : Fin m → Prop := fun a => P a.rev
  have hStep (a b : Fin m) (hab : b.val = a.val + 1) (ha : Q a) : Q b := by
    apply step b.rev a.rev
    · change m - (a.val + 1) = m - (b.val + 1) + 1
      omega
    · exact ha
  have hrev : j.rev.val ≤ i.rev.val := by
    change m - (j.val + 1) ≤ m - (i.val + 1)
    omega
  have hstart : Q j.rev := by simpa [Q] using hj
  have hout := fin_chain_forward hStep j.rev i.rev hrev hstart
  simpa [Q] using hout

/-- A leftmost-to-rightmost edge test specialized to a single row. -/
theorem table_horizontal {n R : ℕ} {shape : Shape n R} (h : AvoidsTable shape)
    (i : Fin n) (a b : Fin (R + 1)) (hab : b.val = a.val + 1) :
    horizontalForbidden (shape (i, a)) (shape (i, b)) = false :=
  h.1 (i, a) (i, b) ⟨rfl, hab⟩

/-- A top-to-bottom edge test specialized to a single column. -/
theorem table_vertical {n R : ℕ} {shape : Shape n R} (h : AvoidsTable shape)
    (i j : Fin n) (c : Fin (R + 1)) (hij : j.val = i.val + 1) :
    verticalForbidden (shape (i, c)) (shape (j, c)) = false :=
  h.2 (i, c) (j, c) ⟨rfl, hij⟩

/-- To the right of an unborn site, the next site is unborn. -/
private theorem horizontal_unborn_after {a b : Phase} (h : horizontalForbidden a b = false)
    (ha : a = .unborn) : b = .unborn := by
  subst a
  cases b <;> simp [horizontalForbidden] at h ⊢

/-- Immediately to the left of a dead site, the next site is dead. -/
private theorem horizontal_dead_before {a b : Phase} (h : horizontalForbidden a b = false)
    (hb : b = .dead) : a = .dead := by
  subst b
  cases a <;> simp [horizontalForbidden] at h ⊢

/-- Immediately after an active site, the next site is unborn. -/
private theorem horizontal_active_after {a b : Phase} (h : horizontalForbidden a b = false)
    (ha : a.Active) : b = .unborn := by
  rcases ha with rfl | rfl <;> cases b <;> simp [horizontalForbidden] at h ⊢

/-- An unborn site must have an unborn site immediately above it. -/
private theorem vertical_unborn_above {a b : Phase} (h : verticalForbidden a b = false)
    (hb : b = .unborn) : a = .unborn := by
  subst b
  cases a <;> simp [verticalForbidden] at h ⊢

/-- A dead site has a dead site immediately below it. -/
private theorem vertical_dead_below {a b : Phase} (h : verticalForbidden a b = false)
    (ha : a = .dead) : b = .dead := by
  subst a
  cases b <;> simp [verticalForbidden] at h ⊢

/-- A second-phase site must have a second-phase site immediately above it. -/
private theorem vertical_second_above {a b : Phase} (h : verticalForbidden a b = false)
    (hb : b = .second) : a = .second := by
  subst b
  cases a <;> simp [verticalForbidden] at h ⊢

/-- Along every row, the first column is not unborn and the last column is
neither dead nor second when all three corners pass. -/
theorem corner_rules_each_row {n R : ℕ} {shape : Shape n R} {hn : 0 < n}
    (h : AvoidsTable shape) (hb : CornerRules hn shape) (i : Fin n) :
    shape (i, 0) ≠ .unborn ∧ shape (i, Fin.last R) ≠ .dead ∧
      shape (i, Fin.last R) ≠ .second := by
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hstart : first.val ≤ i.val := Nat.zero_le _
  have hend : i.val ≤ last.val := by change i.val ≤ n - 1; have := i.isLt; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    exact hb.1 (fin_chain_backward (P := fun j => shape (j, 0) = .unborn)
      (fun a b hab => vertical_unborn_above (table_vertical h a b 0 hab)) first i hstart hu)
  · intro hd
    exact hb.2.1 (fin_chain_forward (P := fun j => shape (j, Fin.last R) = .dead)
      (fun a b hab => vertical_dead_below (table_vertical h a b (Fin.last R) hab)) i last hend hd)
  · intro hs
    exact hb.2.2 (fin_chain_backward (P := fun j => shape (j, Fin.last R) = .second)
      (fun a b hab => vertical_second_above (table_vertical h a b (Fin.last R) hab)) first i hstart hs)

/-- A row consists of dead sites, one active site and unborn sites. -/
structure RowShape {n R : ℕ} (shape : Shape n R) (i : Fin n) (col : Fin (R + 1)) : Prop where
  /-- The unique active column's particle. -/
  active : (shape (i, col)).Active
  /-- All sites before the active column are dead. -/
  before : ∀ j : Fin (R + 1), j.val < col.val → shape (i, j) = .dead
  /-- All sites after the active column are unborn. -/
  after : ∀ j : Fin (R + 1), col.val < j.val → shape (i, j) = .unborn

/-- With the two inert boundary exclusions, the first nondead column is the unique active site. -/
theorem row_shape_of_table {n R : ℕ} {shape : Shape n R} (h : AvoidsTable shape)
    (i : Fin n) (hLeft : shape (i, 0) ≠ .unborn) (hRight : shape (i, Fin.last R) ≠ .dead) :
    ∃ col : Fin (R + 1), RowShape shape i col := by
  classical
  let nondead : Finset (Fin (R + 1)) := Finset.univ.filter fun c => shape (i, c) ≠ .dead
  have hnonempty : nondead.Nonempty := ⟨Fin.last R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRight⟩⟩
  let col := nondead.min' hnonempty
  have hmem : col ∈ nondead := Finset.min'_mem nondead hnonempty
  have hcd : shape (i, col) ≠ .dead := (Finset.mem_filter.mp hmem).2
  have hbefore (j : Fin (R + 1)) (hj : j.val < col.val) : shape (i, j) = .dead := by
    by_contra hnd
    have hmem : j ∈ nondead := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩
    have hmin : col ≤ j := Finset.min'_le nondead j hmem
    exact (Nat.not_lt_of_ge hmin) hj
  have hcu : shape (i, col) ≠ .unborn := by
    intro hu
    by_cases hz : col.val = 0
    · have hEq : col = 0 := Fin.ext hz
      exact hLeft (hEq ▸ hu)
    · let prev : Fin (R + 1) := ⟨col.val - 1, by have := col.isLt; omega⟩
      have hPred : col.val = prev.val + 1 := by dsimp [prev]; omega
      have hPD : shape (i, prev) = .dead := hbefore prev (by omega)
      have hh := table_horizontal h i prev col hPred
      rw [hPD, hu] at hh
      cases hh
  have ha : (shape (i, col)).Active := by
    generalize hg : shape (i, col) = p at hcd hcu ⊢
    cases p <;> simp [Phase.Active] at hcd hcu ⊢
  refine ⟨col, ⟨ha, hbefore, ?_⟩⟩
  intro j hj
  let next : Fin (R + 1) := ⟨col.val + 1, by have := j.isLt; omega⟩
  have hNext : shape (i, next) = .unborn :=
    horizontal_active_after (table_horizontal h i col next rfl) ha
  exact fin_chain_forward (P := fun c => shape (i, c) = .unborn)
    (fun a b hab => horizontal_unborn_after (table_horizontal h i a b hab)) next j
    (by change col.val + 1 ≤ j.val; omega) hNext

/-- All three additional corner exclusions hold on every original legal shape. -/
theorem legal_corner_rules {n R : ℕ} {shape : Shape n R} (hn : 0 < n) (h : LegalShape shape) :
    CornerRules hn shape := by
  have ht := legal_avoids_table h
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_, legal_last_phase h first⟩
  · intro hu
    obtain ⟨col, ha, _⟩ := legal_row_active h first
    have he := fin_chain_forward (P := fun c => shape (first, c) = .unborn)
      (fun a b hab => horizontal_unborn_after (table_horizontal ht first a b hab)) 0 col (Nat.zero_le _) hu
    simp [he, Phase.Active] at ha
  · intro hd
    obtain ⟨col, ha, _⟩ := legal_row_active h last
    have he := fin_chain_backward (P := fun c => shape (last, c) = .dead)
      (fun a b hab => horizontal_dead_before (table_horizontal ht last a b hab))
      col (Fin.last R) (Nat.le_of_lt_succ col.isLt) hd
    simp [he, Phase.Active] at ha

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
