/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.CarlemanLin24.MainResults.TrajectoryError
import Mathlib.Tactic.FinCases

/-!
The order-one source error bound and a two-coordinate check of the locked
off-diagonal block convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators
open Set

namespace QatlibTests.CarlemanTrajectory

open Qatlib.Papers.CarlemanLin24.MainResults.Source
open Qatlib.Papers.CarlemanLin24.MainResults

/-- The first-order solution meets the target tolerance whenever the source
constant times the elapsed time fits the error budget. -/
theorem order_one_tolerance {n : ℕ}
    (F1 : Matrix (Fin n) (Fin n) ℂ) (F2 : Matrix (Fin n) (PairIdx n) ℂ)
    (W Winv : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (Δ μ T δ : ℝ) (hT : 0 ≤ T) (hass : AssumptionOne F1 W Winv d Δ)
    (x y : ℝ → Vec n) (hinit : x 0 = y 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (quadraticField F1 F2 (x t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (F1.mulVec (y t)) t)
    (hbound : ∀ t ∈ Icc 0 T, vecL1 (x t) ≤ μ)
    (hbudget : errorConstant W Winv F2 μ * T ≤ δ) :
    vecL1 (x T - y T) ≤ δ :=
  (first_order_trajectory_error F1 F2 W Winv d Δ μ T hT hass x y hinit hx hy hbound).trans hbudget

/-- The locked order-one insertion imposes an extra condition on the
coordinate at which the quadratic map acts. -/
private theorem order_one_insertion {n : ℕ} (F2 : Matrix (Fin n) (PairIdx n) ℂ)
    (i : Fin n) (p : PairIdx n) :
    kronF2 F2 1 (fun _ => i) p = if i = p 1 then F2 i p else 0 := by
  have hp : pairAt p (0 : Fin 1) = p := by
    funext j
    apply congrArg p
    fin_cases j <;> decide
  simp [kronF2, hp]

/-- A quadratic term sending the square of the second coordinate to the
first distinguishes the locked forcing from the quadratic field. -/
theorem locked_forcing_mismatch :
    let F2 : Matrix (Fin 2) (PairIdx 2) ℂ :=
      fun i p => if i = 0 ∧ p = (fun _ => 1) then 1 else 0
    let x : Vec 2 := fun i => if i = 1 then 1 else 0
    quadraticField (0 : Matrix (Fin 2) (Fin 2) ℂ) F2 x 0 = 1 ∧
      forcingVec (N := 1) F2 x ⟨0, fun _ => 0⟩ = 0 := by
  classical
  let Q : Matrix (Fin 2) (PairIdx 2) ℂ :=
    fun i p => if i = 0 ∧ p = (fun _ => 1) then 1 else 0
  let z : Vec 2 := fun i => if i = 1 then 1 else 0
  change quadraticField (0 : Matrix (Fin 2) (Fin 2) ℂ) Q z 0 = 1 ∧
    forcingVec (N := 1) Q z ⟨0, fun _ => 0⟩ = 0
  constructor
  · simp only [quadraticField, Matrix.zero_mulVec, zero_add, Matrix.mulVec, dotProduct, Q,
      true_and, z]
    rw [Finset.sum_eq_single (fun _ : Fin 2 => (1 : Fin 2))]
    · simp
    · intro p _ hp
      simp [hp]
    · simp
  · simp only [forcingVec, Fin.val_zero, zero_add, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro p _
    change kronF2 Q 1 (fun _ => (0 : Fin 2)) p * tensorPower z 2 p = 0
    rw [order_one_insertion Q 0 p]
    by_cases hp : p = (fun _ : Fin 2 => (1 : Fin 2))
    · subst p
      simp
    · simp [Q, hp]

end QatlibTests.CarlemanTrajectory
