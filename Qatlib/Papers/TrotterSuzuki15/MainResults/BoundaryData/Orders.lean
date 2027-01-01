/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.MeasuredCost
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite optimization of the actual integer pulse length
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Order
variable {c : ℕ → ℝ} {a b X Y : ℝ}


/-- Dimensionless order exponent at the recursion index k,
whose physical product order is 2(k+1). -/
def rate (k : ℕ) : ℝ := 1/(2*((k+1:ℕ):ℝ))

/-- Number of full recursive blocks, written in terms of two
dimensionless physical parameters X and Y. -/
def blocks (c : ℕ → ℝ) (X Y : ℝ) (k : ℕ) :=
  max 1 ⌈Y * orderRoot k (2*(c k+1)*X)⌉₊

/-- Integer pulse charge at the specified order. The sequence
c supplies the actual fixed-order error bounds. -/
def cost (c : ℕ → ℝ) (X Y : ℝ) (k : ℕ) := blocks c X Y k * (4*5^k)

/-- Every candidate includes at least one complete block. -/
theorem full_block (c : ℕ → ℝ) (X Y : ℝ) (k : ℕ) : 4*5^k ≤ cost c X Y k := by
  exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)

/-- The pulse length strictly exceeds its recursion index. -/
theorem index_bound (c : ℕ → ℝ) (X Y : ℝ) (k : ℕ) : k < cost c X Y k := by
  refine lt_of_lt_of_le ?_ (full_block c X Y k)
  have h : k < 5^k := Nat.lt_pow_self (by decide)
  omega

/-- A finite set of candidates containing every global minimizer. -/
def choices (c : ℕ → ℝ) (X Y : ℝ) := Finset.range (cost c X Y 0)

/-- At least the second-order product is considered. -/
theorem nonempty_choices (c : ℕ → ℝ) (X Y : ℝ) : (choices c X Y).Nonempty :=
  ⟨0,Finset.mem_range.mpr (index_bound c X Y 0)⟩

/-- Select one minimizer of the integer charge on the finite
candidate set. No regularity in the family of constants is
assumed. -/
def winner (c : ℕ → ℝ) (X Y : ℝ) :=
  (Finset.exists_min_image (choices c X Y) (cost c X Y) (nonempty_choices c X Y)).choose

/-- The selected index belongs to the stated finite search. -/
theorem winner_mem (c : ℕ → ℝ) (X Y : ℝ) : winner c X Y ∈ choices c X Y :=
  (Finset.exists_min_image _ (cost c X Y) (nonempty_choices c X Y)).choose_spec.1

/-- The selected integer pulse charge. -/
def minimum (c : ℕ → ℝ) (X Y : ℝ) := cost c X Y (winner c X Y)

/-- The finite search minimizes over every nonnegative order
index, including those outside the finite candidate set. -/
theorem minimal (c : ℕ → ℝ) (X Y : ℝ) (k : ℕ) :
    minimum c X Y ≤ cost c X Y k := by
  have h : ∀ j ∈ choices c X Y, minimum c X Y ≤ cost c X Y j :=
    (Finset.exists_min_image _ (cost c X Y) (nonempty_choices c X Y)).choose_spec.2
  by_cases hm : k < cost c X Y 0
  · exact h _ (Finset.mem_range.mpr hm)
  exact (h 0 (Finset.mem_range.mpr (index_bound c X Y 0))).trans
    ((le_of_not_gt hm).trans (index_bound c X Y k).le)

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
