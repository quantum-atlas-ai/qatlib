/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Sampler
public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Two-pass counting on an unknown data table with exact lookup charges
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}


open Adaptive
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The distribution of a clock read from the actual value-query word. -/
def clock (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b) (hP : 2 ≤ P) :
    FinDist (Fin P) where
  prob z := MeasureProb (output hN hP T v)
    (({p | p.1 = z} : Finset (Registers P (Fin N))) ×ˢ Finset.univ)
  nonneg z := by rw [lookup_born];exact (law hN (hits T v) hP).nonneg _
  sum_one := by simp_rw [lookup_born];exact (law hN (hits T v) hP).sum_one

/-- Clock probabilities agree at every size, even when T is queried only
after the earlier observations have been made. -/
theorem clock_eq (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b)
    (hP : 2 ≤ P) (z : Fin P) :
    (clock hN T v hP).prob z = (law hN (hits T v) hP).prob z :=
  lookup_born hN hP T v z

/-- The query charge of both compiled words in the measured branch. -/
def doubleReads (hN : 0 < N) (v : BitVec b) (c : ℝ) (p : Pair N c) :=
  QueryCount (sampler hN (first N c) v) + QueryCount (sampler hN (nextSize N c p.1) v)

/-- This event is expressed directly in actual value lookups and the
real-valued estimator reported by the last measured label. -/
def recovered (hN : 0 < N) (v : BitVec b) (c : ℝ) (t : ℕ) :=
  Finset.univ.filter fun p : Pair N c =>
    rounded N p.2 = t ∧ (doubleReads hN v c p:ℝ) < 10*c*sqrt N*max 1 (sqrt t)

theorem double_reads (hN : 0 < N) (v : BitVec b) (c : ℝ) (p : Pair N c) :
    doubleReads hN v c p = 2 * queries N c p.1 := by
  rw [doubleReads,(sampler_counts hN (start N c) v).2.1,
    (sampler_counts hN (sizes N c p.1).2 v).2.1,queries,mul_add]

/-- Without any advice about the marked count, the two physical table
runs return its exact value within the stated budget with probability
strictly greater than 65 percent. -/
theorem exact_reads (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b)
    {c : ℝ} (hc : 14 ≤ c) :
    65/100 < ∑ p ∈ recovered hN v c (hits T v).card,
      (clock hN T v (start N c)).prob p.1 *
      (clock hN T v (sizes N c p.1).2).prob p.2 := by
  simp_rw [clock_eq]
  refine (two_pass hN (hits T v) hc).trans_le ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun p _ _ => (pairLaw hN (hits T v) c).nonneg p)
  intro p hp
  obtain ⟨he,_,hb⟩ := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,?_⟩
  rw [double_reads,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hb]

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
