/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Pivot
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Squares
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical tridiagonal form with the original three-bit driver
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

open Finset Coherent

open Inertia

namespace Cert

variable {n : ℕ} (C : Cert n)

/-- Physical interpolation parameter. -/
def time : ℝ := (C.a:ℝ)/C.b

/-- Positive multiplier taking energies into integer test units. -/
def scale : ℝ := 12*(C.b:ℝ)

/-- Physical spectral threshold. -/
def level : ℝ := C.e/(2*(C.b:ℝ))

/-- A scaled (negated) off-diagonal entry in the symmetric sector. -/
def bond (i : Fin n) : ℝ := 6*((C.b:ℝ)-C.a)*(Nat.choose (n-1) 2:ℝ)*edge n i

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
    (C.diag i : ℝ) = C.scale * ((1-C.time)*(Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2) + C.time*cost13 3 n i - C.level) := by
  have hp : (C.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold diag time level scale cost13
  dsimp only
  push_cast
  field_simp
  ring

private theorem edge_entry (hb : 0 < C.b) (i : Fin n) :
    2 * C.bond i = C.scale * ((1-C.time)*(Nat.choose (n-1) 2:ℝ))*edge n i := by
  have hp : (C.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold time scale bond
  field_simp
  ring

/-- The actual quadratic form including the original field multiplier. -/
theorem energy (x : Fin (n+1) → ℝ) (s E : ℝ) :
    excess (symH 3 n s) E x =
      (∑ i, ((1-s)*(Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2) + s*cost13 3 n i.val - E) * (x i)^2) -
        (1-s)*(Nat.choose (n-1) 2:ℝ) * ∑ i : Fin n, edge n i * x i.castSucc * x i.succ := by
  rw [excess,symH,spinH0,mean_add,mean_smul,mean_smul,mean_smul,driver,transverse,
    symHP,mean_diag]
  have hs (i : Fin (n+1)) : s * cost13 3 n i * (x i)^2 = s * (x i^2 * cost13 3 n i) := by ring
  simp only [Inertia.mass,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,hs,← mul_sum]
  ring

/-- Exact identity on arbitrary real vectors, with no normalization premise. -/
theorem scaled (hb : 0 < C.b) (x : Fin (n+1) → ℝ) :
    tri (fun i => (C.diag i : ℝ)) C.bond x =
      C.scale * excess (symH 3 n C.time) C.level x := by
  rw [tri,energy,mul_sub,mul_sum,← mul_assoc,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [diagonal_entry C hb];ring
  · exact sum_congr rfl fun i _ => by rw [edge_entry C hb];ring

end Cert

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
