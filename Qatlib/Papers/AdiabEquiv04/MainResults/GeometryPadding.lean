/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrangedCircuit

@[expose] public section

/-!
# Adding identity rounds to the geometrical circuit

[AharonovEtAl2007Adiabatic], §4.1 and §4.5, use identity gates
after the original arranged circuit. Padding by complete rounds
preserves the geometric schedule and every logical prefix.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.ArrangedCircuit

/-- An identity on one row gives the full identity. -/
private theorem one_row_identity {n : ℕ} (i : Fin n) : oneRowMatrix i 1 = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [oneRowMatrix]
  · rw [Matrix.one_apply, ite_eq_right hxy, oneRowMatrix]
    split
    next hs =>
      rw [Matrix.one_apply, ite_eq_right]
      intro hi
      apply hxy
      funext j
      by_cases hj : j = i
      · simpa only [hj] using hi
      · exact hs j hj
    next => rfl

/-- An identity on the two addressed wires gives the full identity. -/
private theorem adjacent_identity {n : ℕ} (g : TwoQubitGate n) (h : g.W = 1) :
    gateMatrix g = 1 := by
  ext x y
  simp only [gateMatrix, h, Matrix.one_apply, Prod.mk.injEq]
  by_cases hxy : x = y
  · subst y
    simp
  · rw [ite_eq_right hxy]
    split
    next hs =>
      rw [ite_eq_right]
      rintro ⟨hi, hj⟩
      apply hxy
      funext k
      by_cases hki : k = g.i
      · simpa only [hki] using hi
      · by_cases hkj : k = g.j
        · simpa only [hkj] using hj
        · exact hs k hki hkj
    next => rfl

/-- Preserve the declared gate table and append complete identity rounds. -/
def padRounds {n R : ℕ} (C : ArrangedCircuit n R) (P : ℕ) : ArrangedCircuit n (R + P) where
  top r := if h : r.val < R then C.top ⟨r.val, h⟩ else 1
  adjacent r i hi := if h : r.val < R then C.adjacent ⟨r.val, h⟩ i hi else 1

/-- Every slot in an original round retains exactly its designated gate. -/
theorem padded_round_before {n R : ℕ} (C : ArrangedCircuit n R) (P : ℕ) (r : Fin (R + P))
    (k : Fin (2 * n)) (hr : r.val < R) :
    (C.padRounds P).roundMatrix r k = C.roundMatrix ⟨r.val, hr⟩ k := by
  unfold roundMatrix
  by_cases h0 : k.val = 0
  · simp [h0, padRounds, hr]
  · by_cases hk : k.val < n
    · simp [h0, hk, adjacentGate, padRounds, hr]
    · simp [h0, hk]

/-- Every slot in an appended round acts as identity on the complete data register. -/
theorem padded_round_after {n R : ℕ} (C : ArrangedCircuit n R) (P : ℕ) (r : Fin (R + P))
    (k : Fin (2 * n)) (hr : R ≤ r.val) : (C.padRounds P).roundMatrix r k = 1 := by
  unfold roundMatrix
  by_cases h0 : k.val = 0
  · simp only [h0, dite_true, padRounds, dite_eq_right (Nat.not_lt.mpr hr)]
    exact one_row_identity _
  · by_cases hk : k.val < n
    · simp only [h0, hk, dite_false, dite_true]
      apply adjacent_identity
      simp [adjacentGate, padRounds, Nat.not_lt.mpr hr]
    · simp [h0, hk]

/-- The arranged clock grows by exactly two sweeps per additional row round. -/
theorem padded_length (n R P : ℕ) :
    clockLength n (R + P) = clockLength n R + 2 * n * P := by
  simp only [clockLength, mul_add]

/-- The padded logical step agrees with the source step at every index, including beyond the source clock. -/
theorem padded_gate_eq {n R : ℕ} (C : ArrangedCircuit n R) (P k : ℕ) :
    (C.padRounds P).gateMatrixAt k = C.gateMatrixAt k := by
  by_cases hk : k < clockLength n R
  · have hk' : k < clockLength n (R + P) := by rw [padded_length]; omega
    simp only [gateMatrixAt, dite_eq_left hk, dite_eq_left hk']
    apply padded_round_before
  · by_cases hk' : k < clockLength n (R + P)
    · simp only [gateMatrixAt, dite_eq_left hk', dite_eq_right hk]
      apply padded_round_after
      have hn : 0 < 2 * n := by
        by_contra h
        have hz : n = 0 := by omega
        simp [clockLength, hz] at hk'
      apply (Nat.le_div_iff_mul_le hn).2
      simpa only [clockLength, Nat.mul_comm R] using le_of_not_gt hk
    · simp only [gateMatrixAt, dite_eq_right hk, dite_eq_right hk']

/-- The logical prefix of the padded sequence equals the corresponding prefix of the source sequence. -/
theorem padded_prefix_eq {n R : ℕ} (C : ArrangedCircuit n R) (P k : ℕ) :
    (C.padRounds P).prefixMatrix k = C.prefixMatrix k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixMatrix, prefixMatrix, padded_gate_eq, ih]

/-- Any prefix at or after the original clock end has the circuit's final logical action. -/
theorem terminal_prefix {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ) (hk : clockLength n R ≤ k) :
    C.prefixMatrix k = C.prefixMatrix (clockLength n R) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [prefixMatrix, gateMatrixAt, dite_eq_right (Nat.not_lt.mpr hk), Matrix.one_mul, ih]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.ArrangedCircuit
