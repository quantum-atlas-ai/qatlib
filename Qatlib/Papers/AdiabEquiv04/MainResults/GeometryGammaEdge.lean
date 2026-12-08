/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryGammaBasis

@[expose] public section

/-!
# A geometrical propagation edge in the gamma basis

In [AharonovEtAl2007Adiabatic], Claim 4.4, the gate is canceled
by the change of logical basis between its consecutive times.
The resulting edge is a scalar clock edge on each input
label, with zero entries between distinct inputs.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The matrix that equals the supplied data matrix in one clock block and vanishes elsewhere. -/
def timeCorner {n R : ℕ} (t u : Fin (clockLength n R + 1))
    (A : Matrix (CompBasis n) (CompBasis n) ℂ) : Matrix (HistoryCoord n R) (HistoryCoord n R) ℂ :=
  fun a b => if a.1 = t ∧ b.1 = u then A a.2 b.2 else 0

/-- The two diagonal identity blocks and the two signed gate blocks of one clock edge. -/
def gateEdge {n R : ℕ} (t u : Fin (clockLength n R + 1))
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) : Matrix (HistoryCoord n R) (HistoryCoord n R) ℂ :=
  timeCorner t t 1 + timeCorner u u 1 - timeCorner u t U - timeCorner t u Uᴴ

/-- The one-input path matrix of the edge from time t to time u. -/
def pathEdge {L : ℕ} (t u a b : Fin (L + 1)) : ℂ :=
  (if a = t ∧ b = t then 1 else 0) + (if a = u ∧ b = u then 1 else 0) -
    (if a = u ∧ b = t then 1 else 0) - (if a = t ∧ b = u then 1 else 0)

/-- A single clock block is conjugated by the corresponding pair of logical prefixes. -/
theorem rotate_corner {n R : ℕ} (C : ArrangedCircuit n R) (t u : Fin (clockLength n R + 1))
    (A : Matrix (CompBasis n) (CompBasis n) ℂ) :
    (gammaCoords C)ᴴ * timeCorner t u A * gammaCoords C =
      timeCorner t u ((C.prefixMatrix t.val)ᴴ * A * C.prefixMatrix u.val) := by
  classical
  ext a b
  rcases a with ⟨v, x⟩
  rcases b with ⟨w, y⟩
  change historyBlock ((gammaCoords C)ᴴ * timeCorner t u A * gammaCoords C) v w x y = _
  rw [mul_gamma_block, adj_gamma_mul_block]
  have hb : historyBlock (timeCorner t u A) v w = if v = t ∧ w = u then A else 0 := by
    ext i j
    by_cases h : v = t ∧ w = u <;> simp [historyBlock, timeCorner, h]
  rw [hb]
  by_cases h : v = t ∧ w = u
  · rcases h with ⟨rfl, rfl⟩
    simp [timeCorner]
  · simp [timeCorner, h]

/-- The actual prefix update cancels the gate in both directions of the edge. -/
theorem rotate_gate_edge {n R : ℕ} (C : ArrangedCircuit n R) (t u : Fin (clockLength n R + 1))
    (U : Matrix (CompBasis n) (CompBasis n) ℂ)
    (hu : C.prefixMatrix u.val = U * C.prefixMatrix t.val) :
    (gammaCoords C)ᴴ * gateEdge t u U * gammaCoords C = gateEdge t u 1 := by
  have ht := (Matrix.mem_unitaryGroup_iff').mp (C.prefix_unitary t.val)
  have hw := (Matrix.mem_unitaryGroup_iff').mp (C.prefix_unitary u.val)
  rw [Matrix.star_eq_conjTranspose] at ht hw
  have hf : (C.prefixMatrix u.val)ᴴ * U * C.prefixMatrix t.val = 1 := by
    rw [Matrix.mul_assoc, ← hu, hw]
  have hr : (C.prefixMatrix t.val)ᴴ * Uᴴ * C.prefixMatrix u.val = 1 := by
    have h := congrArg Matrix.conjTranspose hf
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
      Matrix.mul_assoc] using h
  simp only [gateEdge, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    rotate_corner, Matrix.mul_one, ht, hw, hf, hr, Matrix.conjTranspose_one]

/-- Each fixed input sees the scalar path edge, and different input labels have zero coupling. -/
theorem gamma_edge_entry {n R : ℕ} (t u v w : Fin (clockLength n R + 1))
    (x y : CompBasis n) :
    gateEdge t u (1 : Matrix (CompBasis n) (CompBasis n) ℂ) (v, x) (w, y) =
      if x = y then pathEdge t u v w else 0 := by
  classical
  by_cases h : x = y <;>
    simp [gateEdge, timeCorner, pathEdge, h]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
