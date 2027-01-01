/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Pivot
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Squares
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The integral tridiagonal test represents the requested spectrum

The matrix under test is precisely twice the denominator times the
physical spike Hamiltonian minus the integer shift. Its off-diagonal
entries are signed real square roots, so the determinant recurrence
uses only their squares.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Finset Coherent

namespace Test

variable {n : ℕ} (C : Test n)

/-- Physical interpolation parameter. -/
def time : ℝ := (C.a:ℝ)/C.b

/-- Positive multiplier taking energies into integer test units. -/
def scale : ℝ := 2*(C.b:ℝ)

/-- Physical spectral threshold. -/
def level : ℝ := C.e/C.scale

/-- A scaled (negated) off-diagonal entry in the symmetric sector. -/
def bond (i : Fin n) : ℝ := ((C.b:ℝ)-C.a) * edge n i

/-- Squaring a bond recovers the integer coefficient of the minor recurrence. -/
theorem bond_sq (i : Fin n) : C.bond i ^ 2 = (C.square (i.val+1) : ℝ) := by
  have hp : (0:ℝ) ≤ n-(i.val:ℝ) := sub_nonneg.mpr (by exact_mod_cast i.isLt.le)
  rw [bond,mul_pow,edge,Real.sq_sqrt (mul_nonneg (by positivity) hp),square]
  push_cast
  ring

/-- The test scale is positive whenever the denominator is. -/
theorem positive (h : 0 < C.b) : 0 < C.scale := by
  unfold scale
  positivity

private theorem diagonal_entry (hb : 0 < C.b) (i : Fin (n+1)) :
    (C.diag i : ℝ) = C.scale * ((1-C.time)*((n:ℝ)/2) + C.time*spikeCost n i - C.level) := by
  have hp : (C.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold diag time level scale spikeCost
  split <;> push_cast <;> field_simp

private theorem edge_entry (hb : 0 < C.b) (i : Fin n) :
    2 * C.bond i = C.scale * (1-C.time) * edge n i := by
  have hp : (C.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold time scale bond
  field_simp

/-- Exact identity on arbitrary real vectors, with no normalization premise. -/
theorem scaled (hb : 0 < C.b) (x : Fin (n+1) → ℝ) :
    tri (fun i => (C.diag i : ℝ)) C.bond x =
      C.scale * excess (spikeField n 1 C.time) C.level x := by
  rw [tri,energy,mul_sub,mul_sum,← mul_assoc,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [diagonal_entry C hb];ring
  · exact sum_congr rfl fun i _ => by rw [edge_entry C hb];ring

end Test

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
