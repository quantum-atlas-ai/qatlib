/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockBoundaryRows

@[expose] public section

/-!
# Exact legal-shape tests after the three corner exclusions

The single-site exclusions supplement the nearest-neighbor tests in
[AharonovEtAl2007Adiabatic], arXiv v2, §4.4.1. The vertical tests
allow a row's active site to stay in the same column or move one
column to the right at the first-phase boundary.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A row transition keeps its active column or advances one column at the phase boundary. -/
private inductive RowFlow (a b : ℕ) (x y : Phase) : Prop
  | stay (hcol : a = b) (hphase : x = .first → y = .first)
  | move (hcol : b = a + 1) (before : x = .second) (after : y = .first)

/-- The printed vertical tests determine the possible transitions of two adjacent rows. -/
private theorem row_flow {n R : ℕ} {shape : Shape n R} (h : AvoidsTable shape)
    {i j : Fin n} (hij : j.val = i.val + 1) {a b : Fin (R + 1)}
    (ha : RowShape shape i a) (hb : RowShape shape j b) :
    RowFlow a.val b.val (shape (i, a)) (shape (j, b)) := by
  have hle : a.val ≤ b.val := by
    by_contra hlt
    have hh := table_vertical h i j b hij
    rw [ha.before b (by omega)] at hh
    rcases hb.active with hf | hs
    · rw [hf] at hh
      cases hh
    · rw [hs] at hh
      cases hh
  by_cases he : a = b
  · subst b
    refine .stay rfl ?_
    intro hf
    rcases hb.active with hs | hs
    · exact hs
    · have hh := table_vertical h i j a hij
      rw [hf, hs] at hh
      cases hh
  · have hne : a.val ≠ b.val := fun hv => he (Fin.ext hv)
    have hInc : b.val = a.val + 1 := by
      by_contra hh
      let next : Fin (R + 1) := ⟨a.val + 1, by have := b.isLt; omega⟩
      have hv := table_vertical h i j next hij
      have hBefore : next.val < b.val := by change a.val + 1 < b.val; omega
      rw [ha.after next (Nat.lt_succ_self _), hb.before next hBefore] at hv
      cases hv
    refine .move hInc ?_ ?_
    · rcases ha.active with hf | hs
      · have hv := table_vertical h i j a hij
        rw [hf, hb.before a (by omega)] at hv
        cases hv
      · exact hs
    · rcases hb.active with hf | hs
      · exact hf
      · have hv := table_vertical h i j b hij
        rw [ha.after b (by omega), hs] at hv
        cases hv

/-- A row's active column and phase determine the whole row. -/
private theorem row_value {n R : ℕ} {shape : Shape n R} {i : Fin n} {c : Fin (R + 1)}
    (h : RowShape shape i c) (j : Fin (R + 1)) :
    shape (i, j) =
      if j.val < c.val then .dead else if j.val = c.val then shape (i, c) else .unborn := by
  by_cases hlt : j.val < c.val
  · simp only [hlt, ite_true, h.before j hlt]
  · by_cases he : j.val = c.val
    · obtain rfl : j = c := Fin.ext he
      simp
    · simp only [hlt, he, ite_false, h.after j (by omega)]

/-- Rows in one column with a single phase cutoff form a down-stage shape. -/
private theorem shape_of_down_rows {n R : ℕ} {shape : Shape n R} {c : Fin n → Fin (R + 1)}
    (hRows : ∀ i, RowShape shape i (c i)) (r : Fin (R + 1)) (k : ℕ)
    (hcol : ∀ i, c i = r) (hp : ∀ i, shape (i, c i) = if i.val < k then .second else .first) :
    shape = downShape r.val k := by
  funext site
  obtain ⟨i,j⟩ := site
  rw [row_value (hRows i) j, hp i, hcol i]
  rfl

/-- Moving the lower rows to the next column gives an up-stage shape. -/
private theorem shape_of_up_rows {n R : ℕ} {shape : Shape n R} {c : Fin n → Fin (R + 1)}
    (hRows : ∀ i, RowShape shape i (c i)) (r s : Fin (R + 1)) (k : ℕ) (hk : k ≤ n)
    (hnext : s.val = r.val + 1) (hcol : ∀ i, c i = if i.val < k then r else s)
    (hp : ∀ i, shape (i, c i) = if i.val < k then .second else .first) :
    shape = upShape r.val (n - k) := by
  funext site
  obtain ⟨i,j⟩ := site
  have hsub : n - (n - k) = k := by omega
  rw [row_value (hRows i) j, hp i, hcol i]
  simp only [upShape, hsub]
  by_cases hi : i.val < k
  · simp only [hi, ite_true]
    split_ifs <;> rfl
  · simp only [hi, ite_false, hnext]
    split_ifs <;> first | rfl | omega

/-- A second-phase row must still be in one of the actual round columns. -/
private theorem second_column_lt {n R : ℕ} {shape : Shape n R} {hn : 0 < n}
    (ht : AvoidsTable shape) (hb : CornerRules hn shape) (i : Fin n) (c : Fin (R + 1))
    (h : shape (i, c) = .second) : c.val < R := by
  by_contra hnot
  have hval : c.val = R := by have := c.isLt; omega
  have hc : c = Fin.last R := Fin.ext hval
  exact (corner_rules_each_row ht hb i).2.2 (hc ▸ h)

/-- Table 1 together with the three explicit corner exclusions characterizes the legal source shapes. -/
theorem legal_iff_table_and_corners {n R : ℕ} (hn : 0 < n) (shape : Shape n R) :
    LegalShape shape ↔ AvoidsTable shape ∧ CornerRules hn shape := by
  refine ⟨fun h => ⟨legal_avoids_table h, legal_corner_rules hn h⟩, ?_⟩
  rintro ⟨ht, hb⟩
  classical
  have hExists (i : Fin n) : ∃ col, RowShape shape i col :=
    row_shape_of_table ht i (corner_rules_each_row ht hb i).1 (corner_rules_each_row ht hb i).2.1
  let c (i : Fin n) : Fin (R + 1) := Classical.choose (hExists i)
  have hRows (i : Fin n) : RowShape shape i (c i) := Classical.choose_spec (hExists i)
  let phase (i : Fin n) : Phase := shape (i, c i)
  have hFlow (i j : Fin n) (hij : j.val = i.val + 1) :
      RowFlow (c i).val (c j).val (phase i) (phase j) :=
    row_flow ht hij (hRows i) (hRows j)
  let top : Fin n := ⟨0, hn⟩
  have hSecondCol (i : Fin n) (hi : phase i = .second) : c i = c top := by
    apply fin_chain_forward (P := fun j => phase j = .second → c j = c top)
      (i := top) (j := i) ?_ (Nat.zero_le _) (fun _ => rfl) hi
    intro a b hab ha hs
    cases hFlow a b hab with
    | stay hc hphase =>
      have haS : phase a = .second := by
        rcases (hRows a).active with hf | hs'
        · have hbF := hphase hf
          rw [hs] at hbF
          cases hbF
        · exact hs'
      exact (Fin.ext hc).symm.trans (ha haS)
    | move _ _ hFirst =>
      rw [hs] at hFirst
      cases hFirst
  let firstRows : Finset (Fin n) := Finset.univ.filter fun i => phase i = .first
  by_cases hFirst : firstRows.Nonempty
  · let k := firstRows.min' hFirst
    have hkMem : k ∈ firstRows := Finset.min'_mem firstRows hFirst
    have hkFirst : phase k = .first := (Finset.mem_filter.mp hkMem).2
    have hBefore (i : Fin n) (hi : i.val < k.val) : phase i = .second := by
      rcases (hRows i).active with hf | hs
      · have hm : i ∈ firstRows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        have hk : k ≤ i := Finset.min'_le firstRows i hm
        exact ((Nat.not_lt_of_ge hk) hi).elim
      · exact hs
    have hFrom (i : Fin n) (hi : k.val ≤ i.val) : phase i = .first ∧ c i = c k := by
      apply fin_chain_forward (P := fun j => phase j = .first ∧ c j = c k) (i := k) (j := i) ?_
        hi ⟨hkFirst, rfl⟩
      intro a b hab ha
      cases hFlow a b hab with
      | stay hc hp => exact ⟨hp ha.1, (Fin.ext hc).symm.trans ha.2⟩
      | move _ hs _ =>
        obtain hh := ha.1
        rw [hs] at hh
        cases hh
    have hPhase (i : Fin n) : phase i = if i.val < k.val then .second else .first := by
      split
      · exact hBefore i (by assumption)
      · exact (hFrom i (by omega)).1
    by_cases hk0 : k.val = 0
    · have hCols (i : Fin n) : c i = c k := (hFrom i (by omega)).2
      have hShape : shape = downShape (c k).val 0 := by
        apply shape_of_down_rows hRows _ _ hCols
        intro i
        exact (hFrom i (by omega)).1
      rw [hShape]
      by_cases hr : (c k).val = R
      · rw [hr]
        exact LegalShape.terminal
      · exact LegalShape.downward _ 0 (by have := (c k).isLt; omega) (Nat.zero_le _)
    · have hTop : phase top = .second := hBefore top (by change 0 < k.val; omega)
      have hRound := second_column_lt ht hb top (c top) hTop
      let prev : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hp : prev.val < k.val := by change k.val - 1 < k.val; omega
      have hPrevCol := hSecondCol prev (hBefore prev hp)
      have hPrev : k.val = prev.val + 1 := by change k.val = k.val - 1 + 1; omega
      cases hFlow prev k hPrev with
      | stay hcol _ =>
        have hJoin : c k = c top := (Fin.ext hcol).symm.trans hPrevCol
        have hCols (i : Fin n) : c i = c top := by
          by_cases h : i.val < k.val
          · exact hSecondCol i (hBefore i h)
          · exact (hFrom i (by omega)).2.trans hJoin
        rw [shape_of_down_rows hRows (c top) k.val hCols hPhase]
        exact LegalShape.downward _ _ hRound (Nat.le_of_lt k.isLt)
      | move hcol _ _ =>
        have hCol : (c k).val = (c top).val + 1 := by simpa only [hPrevCol] using hcol
        have hCols (i : Fin n) : c i = if i.val < k.val then c top else c k := by
          split
          · exact hSecondCol i (hBefore i (by assumption))
          · exact (hFrom i (by omega)).2
        rw [shape_of_up_rows hRows (c top) (c k) k.val (Nat.le_of_lt k.isLt) hCol hCols hPhase]
        exact LegalShape.upward _ _ hRound (by have := k.isLt; omega) (by omega)
  · have hSecond (i : Fin n) : phase i = .second := by
      rcases (hRows i).active with hf | hs
      · exact (hFirst ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩).elim
      · exact hs
    have hCols (i : Fin n) : c i = c top := hSecondCol i (hSecond i)
    have hRound := second_column_lt ht hb top (c top) (hSecond top)
    have hPhase (i : Fin n) : phase i = if i.val < n then .second else .first := by
      rw [ite_eq_left i.isLt]
      exact hSecond i
    rw [shape_of_down_rows hRows (c top) n hCols hPhase]
    exact LegalShape.downward _ n hRound le_rfl

/-- Each added corner exclusion is needed even when the other two are kept. -/
theorem corner_rules_irredundant {n R : ℕ} (hn : 0 < n) :
    (∃ s : Shape n R, AvoidsTable s ∧ ¬ LegalShape s ∧
      s (⟨n - 1, by omega⟩, Fin.last R) ≠ .dead ∧ s (⟨0, hn⟩, Fin.last R) ≠ .second) ∧
    (∃ s : Shape n R, AvoidsTable s ∧ ¬ LegalShape s ∧
      s (⟨0, hn⟩, 0) ≠ .unborn ∧ s (⟨0, hn⟩, Fin.last R) ≠ .second) ∧
    (∃ s : Shape n R, AvoidsTable s ∧ ¬ LegalShape s ∧
      s (⟨0, hn⟩, 0) ≠ .unborn ∧ s (⟨n - 1, by omega⟩, Fin.last R) ≠ .dead) := by
  obtain ⟨hu, hnu⟩ := unborn_table_counterexample (R := R) hn
  obtain ⟨hd, hnd⟩ := dead_table_counterexample (R := R) hn
  obtain ⟨hs, hns⟩ := final_second_table_counterexample (R := R) hn
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => .unborn, hu, hnu, ?_, ?_⟩
    · intro h
      cases h
    · intro h
      cases h
  · refine ⟨fun _ => .dead, hd, hnd, ?_, ?_⟩
    · intro h
      cases h
    · intro h
      cases h
  · refine ⟨downShape R n, hs, hns, ?_, ?_⟩
    · by_cases hz : R = 0
      · subst R
        simp [downShape, hn]
      · have hr : 0 < R := by omega
        simp [downShape, hr]
    · have hr : n - 1 < n := by omega
      simp [downShape, hr]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
