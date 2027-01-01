/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Closure
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.SmoothGauge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong mixed derivatives along both summands and the actual target
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- Every compactly supported multiplication direction has
strong derivatives along any domain flow, by a direct norm bound. -/
theorem observable (n : ℕ) (g : Flow Packet) : (waves n).gen ∈ tests g := by
  obtain ⟨C,hC⟩ := (field_data n).1.continuous.bounded_above_of_compact_support (field_data n).2
  have h (v : Packet) : ‖(waves n).gen v‖ ≤ max C 0 * ‖v‖ := by
    refine Packet.dominated (le_max_right _ _) (fun x => ?_)
    rw [waves_eval,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) (norm_nonneg _)
  let A := ((waves n).gen.mkContinuous _ h).restrictScalars ℝ
  intro v t
  rw [g.commutes]
  exact A.hasFDerivAt.comp_hasDerivAt _ (g.velocity v t)

/-- Testing the spatial derivative alone suffices for all the
other generators on each fixed flow. -/
theorem span_test (g : Flow Packet) (h : drift.gen ∈ tests g) : span ≤ tests g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  match i with
  | 0 => exact h
  | 1 =>
    have hh := (tests g).sub_mem (observable 0 g) h
    rwa [sum_gen,add_sub_cancel_left] at hh
  | n+2 => exact observable (n+1) g

/-- Both active groups have all the mixed strong derivatives
required for differentiating a conjugation. -/
theorem active_test (g : Flow Packet) (hg : g ∈ terms) : span ≤ tests g := by
  apply span_test
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact own_generator drift
  have h := (tests reversePulse).sub_mem (observable 0 reversePulse) (own_generator reversePulse)
  rwa [sum_gen,add_sub_cancel_right] at h

/-- The active translation and first derivative form a finite
stable pair under bracketing with the exact generator. Hence every
observable in the countable span differentiates on the exact orbit. -/
theorem exact_test : span ≤ tests (waves 0) := by
  let H : Fin 2 → Operator Packet := ![drift.gen,(waves 1).gen]
  have hh : Stable (waves 0) H := by
    constructor
    · intro i
      fin_cases i
      · exact drift.skew
      exact (waves 1).skew
    intro i
    fin_cases i
    · change ad (waves 0).gen drift.gen ∈ hull H
      rw [skew_ad,advance]
      exact (hull H).neg_mem (hull_mem H 1)
    change ad (waves 0).gen (waves 1).gen ∈ hull H
    rw [commute]
    exact (hull H).zero_mem
  exact span_test _ (hh.compatible 0)

/-- The counterexample still meets the mixed regularity and
exact-trajectory continuity conditions, for all inputs in the domain. -/
theorem regular : Exact terms span (waves 0) where
  member := by
    intro g hg
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact symbol_mem 0
    exact symbol_mem 1
  bracket := by
    intro g hg Y hy
    apply lie_closed _ hy
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact symbol_mem 0
    exact symbol_mem 1
  derivative := active_test
  sum := exact_sum
  continuous := by
    intro Y hy v
    have he : Compatible (waves 0) Y := exact_test hy
    exact continuous_iff_continuousAt.mpr fun s => (he v s).continuousAt

/-- Even with the strictly positive measured series, the separate
displaced control condition fails. -/
theorem displacement_fails : ¬ Controlled terms 4 (Real.pi/2) :=
  excludes_control regular

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
