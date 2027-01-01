/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The identical pulse schedule at every cutoff and in the full oscillator
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- Real durations and active directions of a single Suzuki block.
No cutoff parameter occurs in the schedule. -/
def plan : ℕ → ℝ → List (Axis × ℝ)
  | 0, u =>
    [(.position,u/2),(.momentum,u/2),(.momentum,u/2),(.position,u/2)]
  | k+1, u =>
    let s := recursiveSuzukiScale k
    let a := plan k (s*u)
    let b := plan k ((1-4*s)*u)
    a ++ a ++ b ++ a ++ a

/-- The r equal recursive blocks of the number-space simulation. -/
def schedule (k : ℕ) (t : ℝ) (r : ℕ) := (List.replicate r (plan k (t/r))).flatten

/-- Evaluating the pulse instructions as cutoff matrices. -/
def realize (w : List (Axis × ℝ)) (D : ℕ) := w.map (fun g => g.1.block g.2 D)

/-- Evaluating the identical instructions as full Hilbert-space unitaries. -/
def run (w : List (Axis × ℝ)) : Gate := (w.map (fun g => g.1.pulse g.2)).prod

/-- One rescaled subblock has precisely the scaled pulse times. -/
theorem scale_list (D : ℕ) (xs : List (Op D)) (a t : ℝ) :
    (xs.map (fun X => a • X)).map (fun Y => NormedSpace.exp (t • Y)) =
      xs.map (fun X => NormedSpace.exp ((a*t) • X)) := by
  simp only [List.map_map,Function.comp_def,smul_smul,mul_comm t a]

/-- Exact list equality between the original matrix generator recursion
and the pulse schedule at any cutoff and any real time. -/
theorem plan_eq (D k : ℕ) (t : ℝ) :
    realize (plan k t) D =
      (recursiveSuzukiGenerators (oscillatorGenerators D) k).map
        (fun X => NormedSpace.exp (t • X)) := by
  induction k generalizing t with
  | zero =>
    rw [recursiveSuzukiGenerators,List.map_append,scale_list,scale_list,
      show (1/2:ℝ)*t = t/2 by ring]
    rfl
  | succ k ih =>
    unfold realize at *
    simp only [plan,List.map_append,ih,recursiveSuzukiGenerators,scale_list]

/-- The finite realization of the schedule is the entire segmented
recursive list, with equality of each factor in order. -/
theorem schedule_eq (D k : ℕ) (t : ℝ) (r : ℕ) :
    realize (schedule k t r) D =
      recursiveSuzukiWord (oscillatorGenerators D) k t r := by
  have h := plan_eq D k (t/r)
  unfold realize at *
  rw [schedule,List.map_flatten,List.map_replicate,h]
  rfl

/-- The physical schedule contains exactly the prescribed number
of one-axis exponentials for every positive r. -/
theorem schedule_length (k : ℕ) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    (schedule k t r).length = r * blockLength k := by
  have h := (recursive_suzuki_actual_simulation_and_cost _ (oscillatorGenerators 1) k r t
    (oscillator_generators_skew 1) hr).2.1
  rw [← schedule_eq,realize,List.length_map] at h
  exact h

/-- The full-space gate is the strong limit of the finite product
in the same order, including when intermediate pulses reach arbitrarily
high occupation levels. -/
theorem run_limit (w : List (Axis × ℝ)) (v : State) :
    Tendsto (fun D => lift (realize w D).prod v) atTop (𝓝 (run w v)) := by
  induction w with
  | nil =>
    simp only [realize,List.map_nil,List.prod_nil,lift_one]
    exact pad_cut_limit v
  | cons g w ih =>
    have he (D : ℕ) : (realize (g::w) D).prod = g.1.block g.2 D * (realize w D).prod := rfl
    simp only [he,lift_mul]
    exact variable_input (g.1.block_unitary g.2) ih (g.1.pulse_limit g.2 _)

/-- The actual library list converges to the segmented physical circuit. -/
theorem schedule_limit (k : ℕ) (t : ℝ) (r : ℕ) (v : State) :
    Tendsto (fun D => lift (recursiveSuzukiWord (oscillatorGenerators D) k t r).prod v)
      atTop (𝓝 (run (schedule k t r) v)) := by
  simpa only [schedule_eq] using run_limit (schedule k t r) v

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
