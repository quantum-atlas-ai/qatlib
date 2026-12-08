/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockRules
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockTime

@[expose] public section

/-!
# The arranged logical circuit used by the geometric history

[AharonovEtAl2007Adiabatic], arXiv v2, §4.1 and Figure 3, place
the first gate on the top row, then two-qubit gates on each new
row and its predecessor. This module uses zero-based row indices.
The reverse sweep carries identity gates.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Embed the one-qubit matrix at its actual row, with identity on every spectator row. -/
def oneRowMatrix {n : ℕ} (row : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (CompBasis n) (CompBasis n) ℂ :=
  fun x y => if ∀ i : Fin n, i ≠ row → x i = y i then A (x row) (y row) else 0

/-- The logical row immediately above a nonfirst row. -/
def previousRow {n : ℕ} (i : Fin n) : Fin n :=
  ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- An up-stage offset addresses the remaining row, from bottom to top. -/
def upwardRow {n : ℕ} (k : Fin (2 * n)) (hk : n ≤ k.val) : Fin n :=
  ⟨2 * n - 1 - k.val, by have := k.isLt; omega⟩

/-- The arranged input specifies the unitary gate of each downward slot.
The upward slots are identities and carry no additional gates. -/
structure ArrangedCircuit (n R : ℕ) where
  /-- The top-row gate at the start of a round. -/
  top : Fin R → Matrix.unitaryGroup (Fin 2) ℂ
  /-- The gate on the previous row followed by the current row. -/
  adjacent : Fin R → (i : Fin n) → 0 < i.val → Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ

namespace ArrangedCircuit

/-- The two-qubit payload with the actual ordered neighboring rows from Figure 3. -/
def adjacentGate {n R : ℕ} (C : ArrangedCircuit n R) (r : Fin R) (i : Fin n) (hi : 0 < i.val) :
    TwoQubitGate n :=
  ⟨previousRow i, i, fun he => by
    have hv : i.val - 1 = i.val := congrArg Fin.val he
    omega, C.adjacent r i hi, (C.adjacent r i hi).property⟩

/-- The physical support of a nonfirst down gate is a vertical nearest-neighbor edge. -/
theorem adjacent_gate_sites {n R : ℕ} (C : ArrangedCircuit n R) (r : Fin R) (i : Fin n)
    (hi : 0 < i.val) :
    VerticalNeighbor ((C.adjacentGate r i hi).i, r.castSucc) ((C.adjacentGate r i hi).j, r.castSucc) := by
  refine ⟨rfl, ?_⟩
  change i.val = i.val - 1 + 1
  omega

/-- The logical matrix of one within-round step, including the return-stage identity. -/
def roundMatrix {n R : ℕ} (C : ArrangedCircuit n R) (r : Fin R) (k : Fin (2 * n)) :
    Matrix (CompBasis n) (CompBasis n) ℂ :=
  if h0 : k.val = 0 then
    oneRowMatrix (⟨0, by have := k.isLt; omega⟩ : Fin n) (C.top r)
  else if h : k.val < n then
    gateMatrix (C.adjacentGate r ⟨k.val, h⟩ (Nat.pos_of_ne_zero h0))
  else 1

/-- Within a round, the top slot has the declared one-row action. -/
theorem round_top_matrix {n R : ℕ} (C : ArrangedCircuit n R) (hn : 0 < n) (r : Fin R) :
    C.roundMatrix r ⟨0, by omega⟩ = oneRowMatrix (⟨0, hn⟩ : Fin n) (C.top r) := by
  simp [roundMatrix]

/-- A nonfirst downward slot has the declared neighboring-row action. -/
theorem round_adjacent_matrix {n R : ℕ} (C : ArrangedCircuit n R) (r : Fin R) (i : Fin n)
    (hi : 0 < i.val) :
    C.roundMatrix r ⟨i.val, by have := i.isLt; omega⟩ = gateMatrix (C.adjacentGate r i hi) := by
  have h0 : i.val ≠ 0 := Nat.ne_of_gt hi
  simp [roundMatrix, h0, i.isLt]

/-- The return-stage steps keep the logical state unchanged. -/
theorem round_up_identity {n R : ℕ} (C : ArrangedCircuit n R) (r : Fin R) (k : Fin (2 * n))
    (hk : n ≤ k.val) : C.roundMatrix r k = 1 := by
  have h0 : k.val ≠ 0 := by have := k.isLt; omega
  simp [roundMatrix, h0, Nat.not_lt_of_ge hk]

/-- The zero-based sequential gate index determines the round and its step offset. -/
def gateMatrixAt {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ) :
    Matrix (CompBasis n) (CompBasis n) ℂ :=
  if hk : k < clockLength n R then
    have hn : 0 < 2 * n := by
      by_contra h
      have hzero : n = 0 := by omega
      simp [clockLength, hzero] at hk
    have hr : k / (2 * n) < R := by
      apply (Nat.div_lt_iff_lt_mul hn).mpr
      simpa only [clockLength, Nat.mul_comm R] using hk
    C.roundMatrix ⟨k / (2 * n), hr⟩ ⟨k % (2 * n), Nat.mod_lt _ hn⟩
  else 1

/-- The ordered product of the actual arranged gates through the indicated time. -/
def prefixMatrix {n R : ℕ} (C : ArrangedCircuit n R) : ℕ → Matrix (CompBasis n) (CompBasis n) ℂ
  | 0 => 1
  | k + 1 => C.gateMatrixAt k * C.prefixMatrix k

end ArrangedCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
