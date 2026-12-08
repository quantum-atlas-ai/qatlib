/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLegalEndpoints
public import Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation.SpectralPerturbationSharp

@[expose] public section

/-!
# Shape measurement on the physical history state

[AharonovEtAl2007Adiabatic], Section 4.5, measures the four
phases at each site and retains the two-dimensional state of
the active particle in each logical row.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation (normSq_smul_complex)

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The shape outcome retains both basis coordinates of each active site. -/
def geometryShapeProjector {n R : ℕ} (t : Fin (clockLength n R + 1)) :
    Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact basisProj (fun w => shapeOf w = clockShape t)

/-- Decode an unnormalized shape branch by reading the active bit in each row. -/
def geometrySlice {n R : ℕ} (t : Fin (clockLength n R + 1))
    (ψ : Vector (Basis n R)) : Vector (CompBasis n) :=
  fun x => ψ (placeBits (clockShape t) x)

/-- The squared norm of the decoded branch is the actual Born weight of its physical shape. -/
theorem geometry_shape_born {n R : ℕ} (hn : 0 < n) (t : Fin (clockLength n R + 1))
    (ψ : Vector (Basis n R)) : normSq (geometryShapeProjector t *ᵥ ψ) = normSq (geometrySlice t ψ) := by
  classical
  let P := fun w : Basis n R => shapeOf w = clockShape t
  rw [geometryShapeProjector, basisProj_mulVec]
  change (∑ w : Basis n R, Complex.normSq (if P w then ψ w else 0)) =
    ∑ x : CompBasis n, Complex.normSq (ψ (placeBits (clockShape t) x))
  have he (w : Basis n R) :
      Complex.normSq (if P w then ψ w else 0) = if P w then Complex.normSq (ψ w) else 0 := by
    split <;> simp_all
  simp only [he]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (Fintype.sum_equiv (shapeFiberEquiv (clock_shape_legal hn t))
    (fun x => Complex.normSq (ψ (placeBits (clockShape t) x)))
    (fun w => Complex.normSq (ψ w.val)) (fun _ => rfl)).symm

/-- A physical history branch is the actual arranged-circuit state times its clock amplitude. -/
theorem geometry_history_slice {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (t : Fin (clockLength n R + 1)) :
    geometrySlice t (geometryHistory hn C) =
      geometryUniformClock (clockLength n R) t • C.logicalHistory t.val (fun _ => 0) := by
  classical
  funext x
  change geometryHistory hn C (legalWord hn (t, x)) =
    geometryUniformClock (clockLength n R) t * C.logicalHistory t.val (fun _ => 0) x
  rw [← geometry_history_from_clock, geometry_zero_lift_embed, Finset.sum_eq_single t]
  · rw [gamma_coord_entry hn C (t, x) (t, fun _ => 0), C.logical_history_coord]
    simp only [gammaCoords, ite_true]
    exact mul_comm _ _
  · intro u _ hu
    rw [gamma_coord_entry hn C (t, x) (u, fun _ => 0)]
    simp [gammaCoords, Ne.symm hu]
  · simp

/-- The circuit state associated to any prefix has unit squared norm. -/
theorem geometry_prefix_normalized {n R : ℕ} (C : ArrangedCircuit n R) (k : ℕ)
    (x : CompBasis n) : IsNormalized (C.logicalHistory k x) :=
  (normSq_isometry _ (Matrix.mem_unitaryGroup_iff'.mp (C.prefix_unitary k)) _).trans (normSq_basisKet x)

/-- Each legal shape of the ideal physical history has the same Born probability. -/
theorem geometry_history_shape_prob {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (t : Fin (clockLength n R + 1)) :
    normSq (geometryShapeProjector t *ᵥ geometryHistory hn C) =
      1 / ((clockLength n R : ℝ) + 1) := by
  rw [geometry_shape_born hn, geometry_history_slice]
  let a := geometryUniformClock (clockLength n R) t
  let ψ := C.logicalHistory t.val (fun _ => 0)
  have hs : normSq (a • ψ) = Complex.normSq a * normSq ψ := normSq_smul_complex a ψ
  have hp : normSq ψ = 1 := geometry_prefix_normalized C t.val (fun _ => 0)
  rw [hs, hp, mul_one]
  dsimp only [a]
  simp only [geometryUniformClock, Complex.normSq_ofReal, ← pow_two, inv_pow, one_div]
  rw [Real.sq_sqrt (by positivity)]

/-- Normalizing the decoded shape branch produces the actual logical prefix state. -/
theorem geometry_history_shape_decode {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (t : Fin (clockLength n R + 1)) :
    ((Real.sqrt ((clockLength n R : ℝ) + 1) : ℝ) : ℂ) • geometrySlice t (geometryHistory hn C) =
      C.logicalHistory t.val (fun _ => 0) := by
  rw [geometry_history_slice, smul_smul]
  simp only [geometryUniformClock, ← Complex.ofReal_mul]
  rw [mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', Complex.ofReal_one, one_smul]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
