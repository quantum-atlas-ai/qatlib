/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Guard.Precision
public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Passes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual table-law guarantee for the corrected precision variant
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Guard

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive


open Qatlib.Papers.QSearchBoyer96.MainResults.Table
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Terminal records of the corrected procedure. -/
abbrev Record (N : ℕ) (c : ℝ) := Σ z : Fin (first N c), Fin (second N c z)

/-- Both stages here are measured data-table access words. The second
clock is chosen only after reading the first label. -/
def distribution {b : ℕ} (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b)
    (c : ℝ) : FinDist (Record N c) where
  prob p := (clock hN T v (start N c)).prob p.1 *
    (clock hN T v (possible N c p.1)).prob p.2
  nonneg p := mul_nonneg ((clock hN T v (start N c)).nonneg _)
    ((clock hN T v (possible N c p.1)).nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (clock hN T v (start N c)).sum_one
    refine Finset.sum_congr rfl fun z _ => ?_
    change (∑ w : Fin (second N c z), (clock hN T v (start N c)).prob z *
      (clock hN T v (possible N c z)).prob w) = _
    rw [← Finset.mul_sum,(clock hN T v (possible N c z)).sum_one,mul_one]

/-- The two clocks have the same minimum success probability whatever
the marked cardinality. -/
def near (N t : ℕ) (c : ℝ) : Finset (Record N c) :=
  (close (first N c) (phase N t)).sigma
    fun z => close (second N c z) (phase N t)

variable {b : ℕ} (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b) (c : ℝ)

theorem near_mass :
    (8/pi^2)^2 ≤ ∑ p ∈ near N (hits T v).card c, (distribution hN T v c).prob p := by
  have ha : 0 ≤ 8/pi^2 := by positivity
  rw [near,Finset.sum_sigma,sq]
  refine (mul_le_mul_of_nonneg_right (close_mass hN (hits T v) (start N c)) ha).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  change _ ≤ ∑ w ∈ close (second N c z) (phase N (hits T v).card),
    (clock hN T v (start N c)).prob z * (clock hN T v (possible N c z)).prob w
  rw [← Finset.mul_sum]
  simp_rw [clock_eq]
  exact mul_le_mul_of_nonneg_left (close_mass hN (hits T v) (possible N c z))
    ((law hN (hits T v) (start N c)).nonneg _)

/-- The actual number of value lookups in a terminal record. -/
def readsIn (p : Record N c) :=
  QueryCount (sampler hN (first N c) v) + QueryCount (sampler hN (second N c p.1) v)

theorem reads_in (p : Record N c) : readsIn hN v c p = 2 * cost N c p.1 := by
  rw [readsIn,(sampler_counts hN (start N c) v).2.1,
    (sampler_counts hN (possible N c p.1) v).2.1,cost,mul_add]

end Qatlib.Papers.QSearchBoyer98.MainResults.Guard
