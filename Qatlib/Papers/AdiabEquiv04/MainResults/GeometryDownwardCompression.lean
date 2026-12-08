/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardTransfer
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryHistoryBasis
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryUpwardCompression

@[expose] public section

/-!
# Corrected downward propagation in the legal coordinates

The two diagonal terms of arXiv:quant-ph/0405098v2, p. 26, and the
Hermitian gate pair at the locations of Figure 3 are one propagation
term. In the legal time and data basis it is the usual
two-slice clock block with the actual gate off the diagonal.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardStep

/-- The first diagonal sum in the printed down step. -/
def beforeProjector {n R : ℕ} (step : DownwardStep n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj fun w => step.BeforeTest (shapeOf w)

/-- The second diagonal sum in the printed down step. -/
def afterProjector {n R : ℕ} (step : DownwardStep n R) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj fun w => step.AfterTest (shapeOf w)

/-- The two paper diagonal tests and two signed gate directions form a Hermitian matrix. -/
def propagation {n R : ℕ} (step : DownwardStep n R) (C : ArrangedCircuit n R) :
    Hamiltonian (Basis n R) := by
  classical
  let F := step.forwardTransfer C
  refine ⟨step.beforeProjector + step.afterProjector + F + Fᴴ, ?_⟩
  rw [add_assoc]
  exact ((basisProj_isHermitian _).add (basisProj_isHermitian _)).add
    (Matrix.isHermitian_add_transpose_self _)

/-- The before projection is diagonal on precisely the preceding legal fiber. -/
theorem before_proj_legal {n R : ℕ} (step : DownwardStep n R) (s t : Shape n R)
    (hs : LegalShape s) (x y : CompBasis n) :
    step.beforeProjector (placeBits s x) (placeBits t y) =
      if (s = t ∧ x = y) ∧ s = step.beforeShape then 1 else 0 := by
  classical
  unfold beforeProjector basisProj
  have hShape : step.BeforeTest (shapeOf (placeBits s x)) ↔ s = step.beforeShape := by
    rw [shape_place_bits]
    exact step.before_test_iff s hs
  exact ite_congr (propext (and_congr (legal_place_bits_eq hs x y) hShape)) (fun _ => rfl) (fun _ => rfl)

/-- The after projection is diagonal on precisely the following legal fiber. -/
theorem after_proj_legal {n R : ℕ} (step : DownwardStep n R) (s t : Shape n R)
    (hs : LegalShape s) (x y : CompBasis n) :
    step.afterProjector (placeBits s x) (placeBits t y) =
      if (s = t ∧ x = y) ∧ s = step.afterShape then 1 else 0 := by
  classical
  unfold afterProjector basisProj
  have hShape : step.AfterTest (shapeOf (placeBits s x)) ↔ s = step.afterShape := by
    rw [shape_place_bits]
    exact step.after_test_iff s hs
  exact ite_congr (propext (and_congr (legal_place_bits_eq hs x y) hShape)) (fun _ => rfl) (fun _ => rfl)

/-- The exact clock block of the gate in the legal time and data coordinates. -/
def clockEntry {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R)
    (a b : Fin (clockLength n R + 1) × CompBasis n) : ℂ :=
  (if (a.1 = b.1 ∧ a.2 = b.2) ∧ a.1 = s.beforeTime then 1 else 0) +
  (if (a.1 = b.1 ∧ a.2 = b.2) ∧ a.1 = s.afterTime then 1 else 0) +
  (if a.1 = s.afterTime ∧ b.1 = s.beforeTime then -C.gateMatrixAt s.beforeTime.val a.2 b.2 else 0) +
  star (if b.1 = s.afterTime ∧ a.1 = s.beforeTime then -C.gateMatrixAt s.beforeTime.val b.2 a.2 else 0)

/-- Claim 4.4's downward block after correcting the address and placing the actual forward gate. -/
theorem history_compression {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R) :
    let embed := fun a : Fin (clockLength n R + 1) × CompBasis n =>
      (legalWordEquiv (Nat.lt_of_lt_of_le (by decide : 0 < 2) s.height)).toFun a |>.val
    (s.propagation C).mat.submatrix embed embed = fun a b => s.clockEntry C a b := by
  classical
  intro embed
  funext a b
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) s.height
  change (s.propagation C).mat (placeBits (clockShape a.1) a.2) (placeBits (clockShape b.1) b.2) = _
  have ha := clock_shape_legal hn a.1
  have hb := clock_shape_legal hn b.1
  have htime (t u : Fin (clockLength n R + 1)) : clockShape t = clockShape u ↔ t = u :=
    (clock_shape_injective (R := R) hn).eq_iff
  simp only [propagation, Matrix.add_apply, Matrix.conjTranspose_apply,
    s.before_proj_legal _ _ ha, s.after_proj_legal _ _ ha,
    s.transfer_legal_entry C _ _ hb, s.transfer_legal_entry C _ _ ha,
    clockEntry, ← s.before_time_shape, ← s.after_time_shape, htime]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardStep
