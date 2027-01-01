/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.GroundDensity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cutting off the normalized ladder and its raised image
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- A wave orthogonal to the first n modes. Completeness is
not assumed, so this could initially include additional states. -/
def High (n : ℕ) (f : Wave 1) := ∀ j : ℕ, j < n → inner ℂ (mode j) f = 0

/-- Projection onto the first n normalized Hermite functions,
taken on Schwartz space. -/
def firstModes (n : ℕ) (f : Wave 1) :=
  ∑ j ∈ Finset.range n, inner ℂ (mode j) f • mode j

/-- The remaining Schwartz vector. -/
def remainderWave (n : ℕ) (f : Wave 1) := f - firstModes n f

/-- The remainder is orthogonal to every retained mode. -/
theorem high_remainder (n : ℕ) (f : Wave 1) : High n (remainderWave n f) := by
  intro j hj
  rw [remainderWave,inner_sub_right,firstModes,
    orthonormal_mode.inner_right_sum _ (Finset.mem_range.mpr hj),sub_self]

/-- Moving all retained modes up by one still yields vectors
orthogonal to a wave above the correspondingly shifted cutoff. -/
theorem High.raised (h : High (n+1) g) (f : Wave 1) :
    inner ℂ (up (firstModes n f)) g = 0 := by
  rw [firstModes,map_sum,sum_inner]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hh := Finset.mem_range.mp hj
  rw [map_smul,mode_up,inner_smul_left,inner_smul_left,h _ (by omega),mul_zero,mul_zero]

/-- Raised retained modes and the raised remainder are still
orthogonal, by the exact factorization of the energy. -/
theorem High.separate (h : High n g) (f : Wave 1) :
    inner ℂ (up (firstModes n f)) (up g) = 0 := by
  rw [adjoint_up,down_up,inner_add_left,firstModes,map_sum,sum_inner,sum_inner]
  have ha (j : ℕ) (hj : j ∈ Finset.range n) :
      inner ℂ (inner ℂ (mode j) f • mode j) g = 0 := by
    rw [inner_smul_left,h j (Finset.mem_range.mp hj),mul_zero]
  rw [Finset.sum_eq_zero ha,add_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [map_smul,(number_mode j).2,inner_smul_left,inner_smul_left,
    h j (Finset.mem_range.mp hj),mul_zero,mul_zero]

/-- The raising norm cannot increase on dropping a finite set
of initial modes. -/
theorem remainder_up (n : ℕ) (f : Wave 1) : ‖up (remainderWave n f)‖^2 ≤ ‖up f‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((high_remainder n f).separate f)
  rw [← map_add,show firstModes n f + remainderWave n f = f by
    rw [remainderWave,add_sub_cancel]] at h
  simp only [← sq] at h
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h.symm

/-- Splitting off the vacuum also contracts the raising norm. -/
theorem raised_bound (c : ℂ) (f : Wave 1) :
    ‖up f‖^2 ≤ ‖c • mode 0 + up f‖^2 := by
  have he : inner ℂ (c • mode 0) (up f) = 0 := by
    rw [inner_smul_left,adjoint_up,mode_down,inner_zero_left,mul_zero]
  rw [sq ‖_ + _‖,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he,← sq,← sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
