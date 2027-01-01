/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Orbit
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Rows
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact finite Lie trajectory maxima
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}

/-- Nested brackets on the common Lie domain, with one initial
letter and j outer letters from the two active terms. -/
def nestedOp (δ : ℝ) (i : Fin 2) (w : List (Fin 2)) : Operator (Test δ) :=
  w.foldl (fun A j => ad (basis δ j.castSucc) A) (basis δ i.castSucc)

/-- The exact state-dependent measurements in the criterion.
The duration s ranges over the whole specified path. -/
def readings (u : Test δ) (j : ℕ) : Set ℝ :=
  {d | ∃ (i : Fin 2) (w : List (Fin 2)), w.length = j ∧
    ∃ s ∈ Icc 0 clock, d = ‖nestedOp δ i w (orbit u s)‖}

/-- The actual trajectory supremum at bracket order j,
which corresponds to length j+1. -/
def peak (u : Test δ) (j : ℕ) := sSup (readings u j)

/-- A bracket of length three or more vanishes on the
common Lie domain before any upper bound is used. -/
theorem nested_zero (δ : ℝ) (i : Fin 2) (w : List (Fin 2)) (hw : 2 ≤ w.length) :
    nestedOp δ i w = 0 := by
  match w with
  | [] => simp at hw
  | [_] => simp at hw
  | j::k::w =>
    rw [nestedOp,List.foldl_cons,List.foldl_cons,triple]
    clear hw
    induction w with
    | nil => rfl
    | cons j w ih => rw [List.foldl_cons,map_zero];exact ih

/-- Along the actual target orbit all required maxima are
attained and equal to zero, for every choice of input. -/
theorem attained_zero (u : Test δ) (hj : 2 ≤ n) : IsGreatest (readings u n) 0 := by
  constructor
  · refine ⟨0,List.replicate n 0,List.length_replicate,0,
      ⟨le_rfl,by linarith [clock_range.1]⟩,?_⟩
    rw [nested_zero _ _ _ (by simpa using hj),LinearMap.zero_apply,norm_zero]
  rintro d ⟨i,w,hw,s,_,rfl⟩
  rw [nested_zero _ _ _ (by omega),LinearMap.zero_apply,norm_zero]

/-- The criterion uses these exact maxima. -/
theorem peak_zero (u : Test δ) (hj : 2 ≤ n) : peak u n = 0 :=
  (attained_zero u hj).csSup_eq

/-- The first bracket in this noncommutative example has norm
one on the entire normalized trajectory. -/
theorem nontrivial (u : Test δ) (hu : ‖u.val‖ = 1) (s : ℝ) :
    ‖ad (forward δ) (backward δ) (orbit u s)‖ = 1 := by
  rw [bracket,central_eval,norm_smul,Complex.norm_I,one_mul]
  exact (orbit_norm u s).trans hu

/-- The actual series in (4) converges to zero for every
positive order and subdivision count. -/
theorem cost_zero (u : Test δ) (p N r : ℕ) (hp : 0 < p) :
    Converges (2*p) N r clock (peak u) ∧
      Trajectory.budget (2*p) N r clock (peak u) = 0 := by
  have h (i : ℕ) := peak_zero u (show 2 ≤ 2*p+i by omega)
  simp only [Converges,Trajectory.budget,h,mul_zero,summable_zero,tsum_zero,and_self]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
