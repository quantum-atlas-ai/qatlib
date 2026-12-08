/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.CarlemanLin24.MainResults.TensorFlow
import Mathlib.Tactic.NormNum

/-!
Consumers for the corrected Carleman dynamics. The error uses the top-order
forcing and the second-order fixture tests both insertions of a quadratic term.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators
namespace QatlibTests.CarlemanTensorFlow

open Qatlib.Papers.CarlemanLin24.MainResults
open Qatlib.Papers.CarlemanLin24.MainResults.Source

/-- Equal initial data give the homogeneous initial condition for the
forced error equation at arbitrary truncation order. -/
theorem source_error_equation {n N : ℕ} (F1 : Matrix (Fin n) (Fin n) ℂ)
    (F2 : Matrix (Fin n) (PairIdx n) ℂ) (x : ℝ → Vec n)
    (y : ℝ → CarlemanIdx n N → ℂ) (t : ℝ)
    (hinit : y 0 = carlemanInit (x 0))
    (hx : HasDerivAt x (quadraticField F1 F2 (x t)) t)
    (hy : HasDerivAt y ((physicalCarlemanMat F1 F2).mulVec (y t)) t) :
    (fun s => carlemanInit (x s) - y s) 0 = 0 ∧
      HasDerivAt (fun s => carlemanInit (x s) - y s)
        ((physicalCarlemanMat F1 F2).mulVec (carlemanInit (x t) - y t) +
          physicalForcing F2 (x t)) t := by
  exact ⟨by simp [hinit], carlemanError_hasDerivAt F1 F2 x y t hx hy⟩

/-- The quadratic field sending the square of coordinate one to coordinate
zero contributes once from each active slot of the second tensor power. -/
theorem both_quadratic_slots :
    let F2 : Matrix (Fin 2) (PairIdx 2) ℂ :=
      fun i p => if i = 0 ∧ p = (fun _ => 1) then 1 else 0
    let x : Vec 2 := fun _ => 1
    (physicalKronF2 F2 2).mulVec (tensorPower x 3) (fun _ => 0) = 2 := by
  classical
  intro F2 x
  have hcoord : (F2.mulVec (fun _ : PairIdx 2 => 1)) 0 = 1 := by
    simp only [Matrix.mulVec, dotProduct, F2, true_and, mul_one]
    rw [Finset.sum_eq_single (fun _ : Fin 2 => (1 : Fin 2))]
    · simp
    · intro p _ hp
      simp [hp]
    · simp
  rw [physicalKronF2_mul_tensorPower]
  simp only [x, Finset.prod_const_one, mul_one]
  rw [Fin.sum_univ_two, hcoord]
  norm_num

end QatlibTests.CarlemanTensorFlow
