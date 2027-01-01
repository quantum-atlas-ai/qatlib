/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Brackets
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Relations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A genuine finite basis with structure constant one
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
open Trajectory (RowBound rowMax rowMax_bound)

/-- The signed coefficient of the central direction in the
bracket of two basis elements. -/
def coefficient (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Real structure coefficients in the chosen three-element basis. -/
def rows (i j k : Fin 3) : ℝ := if k = 2 then coefficient i j else 0

/-- The finite family closes under the bracket, and its only
nonzero structure coefficients are the two central signs. -/
theorem pair (δ : ℝ) (i j : Fin 3) :
    ad (basis δ i) (basis δ j) = coefficient i j • central δ := by
  have hs (A : Operator (Test δ)) : ad A A = 0 := sub_self _
  have hr : ad (backward δ) (forward δ) = -central δ := by rw [reversed,bracket]
  have hz (A : Operator (Test δ)) : ad (central δ) A = 0 := by rw [reversed,ad_central,neg_zero]
  fin_cases i <;> fin_cases j <;>
    simp [basis,coefficient,bracket,hr,hs,hz,ad_central]

/-- Exact bracket identity in the format of the structure table. -/
theorem table (δ : ℝ) (i j : Fin 3) :
    ad (basis δ i) (basis δ j) = ∑ k, rows i j k • basis δ k := by
  rw [pair,Fin.sum_univ_three]
  simp [rows,basis]

/-- Each row sum is at most one. -/
theorem bound : RowBound rows 1 := by
  intro i j
  rw [Fin.sum_univ_three]
  simp [rows]
  unfold coefficient
  split_ifs <;> norm_num

/-- The structure maximum β in the paper is exactly one,
independently of the scale and of the chosen packet. -/
theorem beta : rowMax rows = 1 := by
  apply le_antisymm bound.rowMax_le
  have hh := rowMax_bound rows 0 1
  rw [Fin.sum_univ_three] at hh
  simpa [rows,coefficient] using hh

/-- Every bracket of depth at least two on this basis vanishes. -/
theorem triple (δ : ℝ) (i j k : Fin 3) :
    ad (basis δ i) (ad (basis δ j) (basis δ k)) = 0 := by
  rw [pair,map_smul,ad_central,smul_zero]

/-- Skewness of the entire three-element basis on the
common dense domain. -/
theorem basis_skew (δ : ℝ) (i : Fin 3) : Skew (basis δ i) := by
  fin_cases i
  · exact (skew δ).1
  · exact (skew δ).2.2.1
  exact (skew δ).2.2.2

/-- One actual strongly continuous physical group acts for
every basis direction, in exactly the order of the table. -/
def groups (hd : 0 < δ) : Fin 3 → ℝ → Gate Ambient := ![right,left hd,commonPhase]

/-- Every listed ambient group realizes its own Lie direction. -/
theorem basis_realized (hd : 0 < δ) (i : Fin 3) :
    Realizes (basis δ i) (groups hd i) := by
  fin_cases i
  · exact right_realizes _
  · exact left_realizes hd
  exact global_realizes _

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
