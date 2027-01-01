/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.SmoothGauge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The counterexample is regular even on all mixed generator orbits
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



/-- Along the total flow each direction belongs to a stable pair.
This proves continuity on all inputs, not just the particular
wave functions in the obstruction. -/
theorem basis_continuous (i : ℕ) (v : Packet) :
    Continuous (fun t => direction i (total.act t v)) := by
  let H : Fin 2 → Operator Packet := ![direction i,(mode 1).gen]
  have hh : Stable total H := by
    constructor
    · intro j
      fin_cases j
      · exact (basisFlow i).skew
      exact (mode 1).skew
    intro j
    fin_cases j
    · obtain ⟨c,hc⟩ := total_first i
      change ad total.gen (direction i) ∈ hull H
      rw [hc]
      exact (hull H).smul_mem c (hull_mem H 1)
    have he : ad total.gen (H 1) = 0 := modes_commute 0 1
    change ad total.gen (H 1) ∈ hull H
    rw [he]
    exact (hull H).zero_mem
  exact hh.continuous 0 v

/-- The gauge example satisfies all the common-domain strong
mixed regularity conditions in the conditional infinite-family
theorem. -/
theorem exact_orbit : Exact pair algebra total where
  member := by
    intro g hg
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact member 0
    exact member 1
  bracket := by
    intro g hg Y hy
    apply closed _ hy
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact member 0
    exact member 1
  derivative := by
    intro g hg
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact basis_test g hg i
  sum := pair_sum
  continuous := by
    intro Y hy v
    induction hy using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨i,rfl⟩ := hY
      exact basis_continuous i v
    | zero => exact continuous_const
    | add _ _ _ _ ih jh => exact ih.add jh
    | smul a _ _ ih => exact continuous_const.smul ih

/-- Convergence of the measured series and strong mixed derivatives
do not imply the displaced Taylor control used in the repair. -/
theorem regular_failure :
    Exact pair algebra total ∧ Converges 2 4 1 (Real.pi/2)
      (maximum pair total input (Real.pi/2)) ∧ ¬ Controlled pair 4 (Real.pi/2) :=
  ⟨exact_orbit,(budget_zero 1 4 1 (by decide) (Real.pi/2)).1,
    displaced_requirement algebra exact_orbit⟩

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
