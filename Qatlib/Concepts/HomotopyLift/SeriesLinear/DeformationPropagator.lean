/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite linear lift of deformation coefficients

After residuals are supplied, applying the inverse auxiliary operator to
each residual gives the forcing of the homotopy deformation recurrence.
The previous-order coupling is strictly lower triangular. Its finite
geometric series solves every retained order simultaneously.
-/

@[expose] public section

namespace Qatlib.Concepts.HomotopyLift.SeriesLinear

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
variable {n : ℕ}

/-- A linear update from the preceding order, with a zero contribution to the first order. -/
def predecessorShift (transition : Fin n → Module.End R X) : Module.End R (Fin n → X) where
  toFun table i := if hi : 0 < i.val then transition i (table ⟨i.val - 1, by omega⟩) else 0
  map_add' a b := by
    funext i
    by_cases hi : 0 < i.val <;> simp [hi]
  map_smul' r table := by
    funext i
    by_cases hi : 0 < i.val <;> simp [hi]

/-- A shift of length `k` vanishes in every row strictly below order `k`. -/
theorem predecessor_shift_pow_vanishes (transition : Fin n → Module.End R X)
    (k : ℕ) (table : Fin n → X) (i : Fin n) (hi : i.val < k) :
    ((predecessorShift transition ^ k) table) i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if hp : 0 < i.val then
      transition i (((predecessorShift transition ^ k) table) ⟨i.val - 1, by omega⟩) else 0) = 0
    split
    · rename_i hp
      rw [ih ⟨i.val - 1, by omega⟩ (by change i.val - 1 < k; omega), map_zero]
    · rfl

/-- The predecessor shift terminates after the number of retained orders. -/
theorem predecessor_shift_nilpotent (transition : Fin n → Module.End R X) :
    predecessorShift transition ^ n = 0 := by
  ext table i
  exact predecessor_shift_pow_vanishes transition n table i i.isLt

/-- The finite propagator sums all shifts that can contribute to any retained order. -/
def finitePropagator (transition : Fin n → Module.End R X) : Module.End R (Fin n → X) :=
  ∑ k ∈ Finset.range n, predecessorShift transition ^ k

/-- The finite propagator is a two-sided inverse of identity minus the predecessor coupling. -/
theorem finite_propagator_inverse (transition : Fin n → Module.End R X) :
    (1 - predecessorShift transition) * finitePropagator transition = 1 ∧
      finitePropagator transition * (1 - predecessorShift transition) = 1 := by
  have hz := predecessor_shift_nilpotent transition
  exact ⟨by simpa [finitePropagator, hz] using mul_neg_geom_sum (predecessorShift transition) n,
    by simpa [finitePropagator, hz] using geom_sum_mul_neg (predecessorShift transition) n⟩

/-- Applying the finite propagator solves the affine deformation recurrence. -/
theorem finite_propagator_solves (transition : Fin n → Module.End R X) (forcing : Fin n → X) :
    finitePropagator transition forcing =
      predecessorShift transition (finitePropagator transition forcing) + forcing := by
  have h := congrArg (fun f : Module.End R (Fin n → X) => f forcing)
    (finite_propagator_inverse transition).1
  change (finitePropagator transition forcing -
    predecessorShift transition (finitePropagator transition forcing)) = forcing at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Any table obeying the affine recurrence agrees with its finite linear lift. -/
theorem finite_propagator_unique (transition : Fin n → Module.End R X) (forcing table : Fin n → X)
    (h : table = predecessorShift transition table + forcing) :
    table = finitePropagator transition forcing := by
  have hstep : (1 - predecessorShift transition) table = forcing := by
    change table - predecessorShift transition table = forcing
    rw [sub_eq_iff_eq_add, add_comm]
    exact h
  calc
    table = (finitePropagator transition * (1 - predecessorShift transition)) table := by
      rw [(finite_propagator_inverse transition).2]
      rfl
    _ = _ := congrArg (finitePropagator transition) hstep

/-- Apply the auxiliary inverse to each residual and multiply by the deformation parameter. -/
def residualForcing (inverseAux : Module.End R X) (hbar : R) : Module.End R (Fin n → X) where
  toFun table i := hbar • inverseAux (table i)
  map_add' a b := by ext i; simp [smul_add]
  map_smul' a b := by ext i; simp [smul_smul, mul_comm]

/-- Lift the residual table to deformation coefficients with the usual first-order switch. -/
def deformationLift (inverseAux : Module.End R X) (hbar : R) : Module.End R (Fin n → X) :=
  finitePropagator (fun _ => (LinearMap.id : Module.End R X)) * residualForcing inverseAux hbar

/-- Order zero in the table is the first deformation coefficient and gets only the
forcing. Every positive order adds the preceding coefficient. -/
theorem deformation_lift_step (inverseAux : Module.End R X) (hbar : R)
    (residuals : Fin n → X) (i : Fin n) :
    deformationLift inverseAux hbar residuals i =
      (if hi : 0 < i.val then deformationLift inverseAux hbar residuals ⟨i.val - 1, by omega⟩
        else 0) + hbar • inverseAux (residuals i) := by
  have h := congrFun (finite_propagator_solves (fun _ : Fin n => (LinearMap.id : Module.End R X))
    (residualForcing inverseAux hbar residuals)) i
  simpa [deformationLift, predecessorShift, residualForcing] using h

/-- When the auxiliary operator is invertible, the lifted table satisfies the
auxiliary equation with the first-order switch. -/
theorem deformation_lift_auxiliary_equation (auxiliary : X ≃ₗ[R] X) (hbar : R)
    (residuals : Fin n → X) (i : Fin n) :
    let y := deformationLift auxiliary.symm.toLinearMap hbar residuals
    auxiliary (y i - (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0)) =
      hbar • residuals i := by
  dsimp only
  rw [deformation_lift_step auxiliary.symm.toLinearMap hbar residuals i, add_sub_cancel_left, map_smul]
  change hbar • auxiliary (auxiliary.symm (residuals i)) = hbar • residuals i
  rw [LinearEquiv.apply_symm_apply]

end Qatlib.Concepts.HomotopyLift.SeriesLinear
