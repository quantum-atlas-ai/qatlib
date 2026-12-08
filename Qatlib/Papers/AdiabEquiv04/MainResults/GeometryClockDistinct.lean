/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockTime

@[expose] public section

/-!
# Different times have different geometrical shapes

For [AharonovEtAl2007Adiabatic], §4.3, the active column in the top
row determines the round. Within a round the active phases and the
cutoff row determine the position in its two stages.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The portion of the shape specified by a round and its step offset. -/
private def roundShape {n R : ℕ} (r k : ℕ) : Shape n R :=
  if k ≤ n then downShape r k else upShape r (k - n)

/-- The first row's active site determines the round column. -/
private theorem top_row_active {n R r k : ℕ} (hn : 0 < n)
    (col : Fin (R + 1)) (hc : col.val = r) (hk : k < 2 * n) :
    (roundShape r k (⟨0, hn⟩, col)).Active := by
  by_cases hd : k ≤ n
  · by_cases h0 : 0 < k <;> simp [roundShape, hd, downShape, Phase.Active, hc, h0]
  · have h0 : 0 < n - (k - n) := by omega
    simp [roundShape, hd, upShape, Phase.Active, hc, h0]

/-- Two distinct offsets in the same round have different shapes. -/
private theorem round_offsets_distinct {n R r k l : ℕ} (hn : 0 < n) (hr : r ≤ R)
    (hl : l < 2 * n) (hkl : k < l) :
    (roundShape (n := n) (R := R) r k) ≠ roundShape r l := by
  intro h
  let col : Fin (R + 1) := ⟨r, by omega⟩
  by_cases hlD : l ≤ n
  · have hkD : k ≤ n := hkl.le.trans hlD
    let row : Fin n := ⟨k, by omega⟩
    have hval := congrFun h (row, col)
    simp [roundShape, downShape, hlD, hkD, row, col, hkl] at hval
  · by_cases hkD : k ≤ n
    · let row : Fin n := ⟨n - 1, by omega⟩
      have hlow : ¬ n - 1 < n - (l - n) := by omega
      have hval := congrFun h (row, col)
      have hle : ¬ r < r := Nat.lt_irrefl _
      simp only [roundShape, ite_eq_left hkD, ite_eq_right hlD, downShape, upShape, row, col,
        hle, ite_false, ite_true, hlow] at hval
      split at hval <;> cases hval
    · let row : Fin n := ⟨n - (l - n), by omega⟩
      have hcut : n - (l - n) < n - (k - n) := by omega
      have hval := congrFun h (row, col)
      simp [roundShape, upShape, hlD, hkD, row, col, hcut] at hval

/-- A bounded time's round quotient is a column of the actual lattice. -/
private theorem time_round_le {n R : ℕ} (t : Fin (clockLength n R + 1)) : t.val / (2 * n) ≤ R := by
  have hsplit := Nat.mod_add_div t.val (2 * n)
  have htime : t.val ≤ 2 * n * R := Nat.le_of_lt_succ t.isLt
  by_contra h
  have hmult := Nat.mul_le_mul_left (2 * n) (show R + 1 ≤ t.val / (2 * n) by omega)
  rw [Nat.mul_succ] at hmult
  by_cases hn : n = 0
  · simp [hn] at h
  · omega

/-- The paper's geometrical clock has a distinct shape for each of its bounded times. -/
theorem clock_shape_injective {n R : ℕ} (hn : 0 < n) :
    Function.Injective (@clockShape n R) := by
  intro a b h
  let r := a.val / (2 * n)
  let s := b.val / (2 * n)
  let k := a.val % (2 * n)
  let l := b.val % (2 * n)
  let row : Fin n := ⟨0, hn⟩
  let colA : Fin (R + 1) := ⟨r, Nat.lt_succ_of_le (time_round_le a)⟩
  let colB : Fin (R + 1) := ⟨s, Nat.lt_succ_of_le (time_round_le b)⟩
  have hp : 0 < 2 * n := by omega
  have hk : k < 2 * n := Nat.mod_lt _ hp
  have hl : l < 2 * n := Nat.mod_lt _ hp
  have ha : (clockShape a (row, colA)).Active := top_row_active hn colA rfl hk
  have hb : (clockShape a (row, colB)).Active := by
    rw [h]
    exact top_row_active hn colB rfl hl
  obtain ⟨unique, _, hUnique⟩ := legal_row_active (clock_shape_legal hn a) row
  have hcol : colA = colB := (hUnique _ ha).trans (hUnique _ hb).symm
  have hr : r = s := congrArg Fin.val hcol
  have heq : (roundShape (n := n) (R := R) r k) = roundShape r l := by
    change roundShape r k = roundShape s l at h
    simpa only [← hr] using h
  have hkl : k = l := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hless | hmore
    · exact round_offsets_distinct hn (time_round_le a) hl hless heq
    · exact round_offsets_distinct hn (time_round_le a) hk hmore heq.symm
  apply Fin.ext
  calc
    a.val = k + 2 * n * r := (Nat.mod_add_div _ _).symm
    _ = l + 2 * n * s := by rw [hr, hkl]
    _ = b.val := Nat.mod_add_div _ _

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
