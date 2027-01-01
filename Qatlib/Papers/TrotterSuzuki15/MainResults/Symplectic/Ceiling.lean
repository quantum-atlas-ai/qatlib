/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Initial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local estimates for the same rounded subdivision
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

open SourceTermCount
variable {L p r : ℕ} {B y t ε : ℝ}

/-- The source ceiling makes one block sufficient when both
time and error budget are divided by the number of segments. -/
theorem one_segment (hL : 0 < L) (hB : 0 < B) (hy : 0 ≤ y) (ht : 0 < t)
    (he : 0 < ε) (hyt : ε ≤ y*t) (hr : 0 < r)
    (hs : sourceSegmentReal p L B y t ε ≤ r) :
    sourceSegments p L B y (t/r) (ε/r) = 1 := by
  have hr' : 0 < (r:ℝ) := by positivity
  have hr₁ : ε/r ≤ y*(t/r) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hyt hr'.le
  apply le_antisymm _ (segments_pos p (by exact_mod_cast hL) hB hy
    (by positivity) (by positivity) hr₁)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_one,segment_factor p (by positivity) hy (by positivity) (by positivity)]
  rw [segment_factor p (by positivity) hy ht he] at hs
  have hh : balance p L y (t/r) (ε/r) = balance p L y t ε := by
    unfold balance
    rw [← mul_div_assoc,div_div_div_cancel_right₀ hr'.ne']
  rw [hh,← mul_div_assoc,div_mul_eq_mul_div]
  exact (div_le_one hr').mpr hs

/-- The physical subinterval is short enough that the graph
height of a low input grows by at most a factor of three. -/
theorem small_inflation (hL : 0 < L) (hB : 0 < B) (hy : 0 ≤ y) (ht : 0 < t)
    (he : 0 < ε) (hyt : ε ≤ y*t) (hr : 0 < r)
    (hs : sourceSegmentReal p L B y t ε ≤ r) :
    Real.exp (L*B*(t/r)) ≤ 3 := by
  have hb := balance_lower p (L := L) (by exact_mod_cast hL) he hyt
  rw [segment_factor p (by positivity) hy ht he] at hs
  have hh : (L:ℝ)*B*t ≤ r := by
    calc
      _ ≤ (5:ℝ)^(p+1)*((L:ℝ)*B*t) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = (5:ℝ)^(p+1)*L*B*t := by ring
      _ ≤ _ := (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ balance p L y t ε by linarith)).trans hs
  have hc : (L:ℝ)*B*(t/r) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_one (by positivity : 0 < (r:ℝ))).mpr hh
  exact (Real.exp_le_exp.mpr hc).trans (by linarith [Real.exp_one_lt_d9])

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
