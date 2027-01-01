/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A congruence identity for the actual physical Hamiltonian
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace BlockTest

open Inertia
variable {C : BlockTest n}

/-- Physical interpolation time of a certificate. -/
def time (C : BlockTest n) := (C.a:ℝ)/C.b

/-- Scalar taking the physical matrix into the integral test units. -/
def scale (C : BlockTest n) := 2*(C.b:ℝ)

/-- Physical level whose inertia is checked. -/
def level (C : BlockTest n) := (C.e:ℝ)/C.scale

/-- A valid denominator gives positive scaling. -/
theorem scale_pos (hb : 0 < C.b) : 0 < C.scale := by
  unfold scale
  positivity

/-- Pair contribution of the physical form after shifting and scaling. -/
theorem layer_energy (hb : 0 < C.b) (i : Fin (n+1)) (x y : ℝ) :
    C.raw i x y = C.scale*(StrongField.localCost 1 C.time i x y+
      (drive C.time*n-C.level)*(x^2+y^2)) := by
  have hp : (C.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold raw StrongField.localCost StrongField.coupling drive strength
    first second cross base level scale time
  push_cast
  field_simp
  ring

/-- Exact congruence after shifting the full two-branch symmetric sector. -/
theorem factorization (hb : 0 < C.b) (h : C.Accepted) (v : Site n → ℝ) :
    C.diagSum (C.move v) = C.scale*excess (bushHLam n 1 C.time) C.level v := by
  have he : ∑ j : Fin (n+1), (v (0,j)^2+v (1,j)^2) = Inertia.mass v := by
    rw [Inertia.mass,Fintype.sum_prod_type,Fin.sum_univ_two,sum_add_distrib]
  have ht : C.scale*(1-C.time) = 2*((C.b:ℝ)-C.a) := by
    have hp : (C.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
    unfold scale time
    field_simp
  rw [total h,link_sum,excess,StrongField.form]
  simp_rw [layer_energy hb]
  rw [← mul_sum,sum_add_distrib,← mul_sum,he]
  unfold Inertia.mass
  linarith only [congrArg (fun t => t*(mean (branch v 0) (spinSx n)+
    mean (branch v 1) (spinSx n))) ht]

/-- Nonnegative diagonal form implies nonnegative excess. -/
theorem nonnegative (hb : 0 < C.b) (h : C.Accepted) {v : Site n → ℝ}
    (hv : 0 ≤ C.diagSum (C.move v)) :
    0 ≤ excess (bushHLam n 1 C.time) C.level v := by
  rw [factorization hb h] at hv
  exact nonneg_of_mul_nonneg_right hv (scale_pos hb)

/-- Strictly negative diagonal form implies strictly negative excess. -/
theorem negative_excess (hb : 0 < C.b) (h : C.Accepted) {v : Site n → ℝ}
    (hv : C.diagSum (C.move v) < 0) :
    excess (bushHLam n 1 C.time) C.level v < 0 := by
  rw [factorization hb h] at hv
  exact neg_of_mul_neg_right hv (scale_pos hb).le

end BlockTest

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
