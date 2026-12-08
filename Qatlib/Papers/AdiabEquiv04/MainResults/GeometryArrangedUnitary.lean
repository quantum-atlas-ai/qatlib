/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrangedCircuit

@[expose] public section

/-!
# Unitary basis changes for geometrical history coordinates

The geometrical history of arXiv:quant-ph/0405098v2, §§4.1–4.3,
uses a one-row gate, neighboring two-row gates and identity slots.
Their arranged prefixes give unitary changes from fixed data
coordinates to the logical-input coordinates at each clock time.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.CircuitLang.WireReg (reidxUnitary reidx_apply)
open Qatlib.Foundations.PureStateMath (TensorGate tensorGate_apply tensorGate_unitary)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

private abbrev OtherRows {n : ℕ} (row : Fin n) := {i : Fin n // i ≠ row}

/-- Separate the addressed logical row from all the spectator rows. -/
private def splitRow {n : ℕ} (row : Fin n) :
    CompBasis n ≃ Fin 2 × (OtherRows row → Fin 2) where
  toFun x := (x row, fun i => x i.val)
  invFun y i := if hi : i = row then y.1 else y.2 ⟨i, hi⟩
  left_inv x := by
    funext i
    by_cases hi : i = row <;> simp [hi]
  right_inv y := by
    apply Prod.ext
    · simp
    · funext i
      simp [i.property]

/-- The single-row matrix used at the top of each round is unitary on the full register. -/
theorem one_row_unitary {n : ℕ} (row : Fin n)
    (A : Matrix.unitaryGroup (Fin 2) ℂ) :
    oneRowMatrix row A ∈ Matrix.unitaryGroup (CompBasis n) ℂ := by
  let e := splitRow row
  let I : Matrix (OtherRows row → Fin 2) (OtherRows row → Fin 2) ℂ := 1
  have hembed : oneRowMatrix row A = Matrix.reindex e.symm e.symm (TensorGate (A : Matrix _ _ ℂ) I) := by
    ext x y
    have hs : (e x).2 = (e y).2 ↔ ∀ i : Fin n, i ≠ row → x i = y i := by
      constructor
      · intro h i hi
        exact congrFun h ⟨i, hi⟩
      · intro h
        funext i
        exact h i.val i.property
    rw [reidx_apply, Equiv.symm_symm, tensorGate_apply]
    change (if ∀ i : Fin n, i ≠ row → x i = y i then A.val (x row) (y row) else 0) =
      A.val (x row) (y row) * I (e x).2 (e y).2
    dsimp only [I]
    rw [Matrix.one_apply]
    by_cases h : (e x).2 = (e y).2
    · rw [ite_eq_left (hs.mp h), ite_eq_left h, mul_one]
    · rw [ite_eq_right (fun h' => h (hs.mpr h')), ite_eq_right h, mul_zero]
  rw [hembed]
  exact reidxUnitary e.symm (tensorGate_unitary A.property (one_mem _))

namespace ArrangedCircuit

/-- Each gate in the paper's arrangement is unitary on the logical data space. -/
theorem round_unitary {n R : ℕ} (C : ArrangedCircuit n R) (r : Fin R) (k : Fin (2 * n)) :
    C.roundMatrix r k ∈ Matrix.unitaryGroup (CompBasis n) ℂ := by
  unfold roundMatrix
  split
  · exact one_row_unitary _ _
  · split
    · exact gate_matrix_unitary _
    · exact one_mem _

/-- The full arranged sequence uses unitaries at every valid time and identity beyond it. -/
theorem gate_at_unitary {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ) :
    C.gateMatrixAt k ∈ Matrix.unitaryGroup (CompBasis n) ℂ := by
  unfold gateMatrixAt
  split
  · exact C.round_unitary _ _
  · exact one_mem _

/-- The input-labelled logical basis at each time is obtained by a unitary prefix. -/
theorem prefix_unitary {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ) :
    C.prefixMatrix k ∈ Matrix.unitaryGroup (CompBasis n) ℂ := by
  induction k with
  | zero => exact one_mem _
  | succ k ih => exact mul_mem (C.gate_at_unitary k) ih

end ArrangedCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
