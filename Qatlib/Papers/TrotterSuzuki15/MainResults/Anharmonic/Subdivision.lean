/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Global
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing a positive integer subdivision at a fixed order
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


variable {C : ℝ}

/-- The positive real root associated with order 2(k+1). -/
def orderRoot (k : ℕ) (a : ℝ) := a ^ (1 / (2*((k+1:ℕ):ℝ)))

/-- Raising this root to the required integral power gives
the original nonnegative number. -/
theorem root_power (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (orderRoot k a)^(2*(k+1)) = a := by
  unfold orderRoot
  rw [one_div,show 2*((k+1:ℕ):ℝ) = ((2*(k+1):ℕ):ℝ) by push_cast; rfl]
  exact Real.rpow_inv_natCast_pow ha (by positivity)

/-- The real demand before rounding. The factor 2(C+1)
allows half the error for tails and enforces a small step
whenever the reference duration is not already small. -/
def demand (q k : ℕ) (C s t ε : ℝ) :=
  t*s^(q-2) * orderRoot k (2*(C+1)*t*s^(2*q)/ε)

/-- The physical count of subintervals. A positive lower
bound also covers zero duration. -/
def subdivisions (q k : ℕ) (C s t ε : ℝ) : ℕ := max 1 ⌈demand q k C s t ε⌉₊

/-- The chosen count is always positive. -/
theorem subdivisions_pos (q k : ℕ) (C s t ε : ℝ) :
    0 < subdivisions q k C s t ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- The integral count is at least its real demand. -/
theorem demand_le (q k : ℕ) (C s t ε : ℝ) :
    demand q k C s t ε ≤ (subdivisions q k C s t ε:ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈demand q k C s t ε⌉₊))

/-- Enforcing integrality and positivity adds at most one
block to the real-valued demand. -/
theorem subdivisions_le (q k : ℕ) (hC : 0 < C) (hs : 1 ≤ s)
    (ht : 0 ≤ t) (he : 0 < ε) :
    (subdivisions q k C s t ε:ℝ) ≤ demand q k C s t ε+1 := by
  have hs₀ := zero_le_one.trans hs
  have hh : 0 ≤ demand q k C s t ε := by unfold demand orderRoot; positivity
  unfold subdivisions
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (le_add_of_nonneg_left hh) (Nat.ceil_lt_add_one hh).le

/-- At precision at most two, every admissible subdivision
has a dimensionless time step at most one. -/
theorem step_short (hC : 0 < C) (hs : 1 ≤ s) (ht : 0 ≤ t)
    (he : 0 < ε) (he' : ε ≤ 2) (hr : 0 < r)
    (hd : demand q k C s t ε ≤ (r:ℝ)) :
    Short q s (t/r) := by
  have hs₀ := zero_le_one.trans hs
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  by_cases hh : t*s^(q-2) ≤ 1
  · exact hh.trans (by exact_mod_cast hr)
  have ha : 1 ≤ 2*(C+1)*t*s^(2*q)/ε := by
    rw [le_div_iff₀ he,one_mul]
    calc
      _ ≤ 2 := he'
      _ ≤ 2*(C+1)*(t*s^(q-2)) := by nlinarith [show 1 < t*s^(q-2) from lt_of_not_ge hh]
      _ ≤ 2*(C+1)*(t*s^(2*q)) := by gcongr; omega
      _ = _ := by ring
  exact (le_mul_of_one_le_right (by positivity) (show 1 ≤ orderRoot k _
    from Real.one_le_rpow ha (by positivity))).trans hd

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
