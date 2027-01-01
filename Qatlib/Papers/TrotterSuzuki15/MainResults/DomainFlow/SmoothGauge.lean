/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong mixed derivatives of the countable Lie family in the obstruction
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



/-- Every successive potential derivative acts boundedly on
the ambient norm, with its own finite constant at a fixed degree. -/
theorem mode_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, ‖(mode n).gen v‖ ≤ M * ‖v‖ := by
  obtain ⟨C,hC⟩ := (tower_data n).1.continuous.bounded_above_of_compact_support (tower_data n).2
  refine ⟨max C 0,le_max_right _ _,fun v => Packet.dominated (le_max_right _ _) fun x => ?_⟩
  change ‖(tower n x : ℂ)*Complex.I*v x‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) (norm_nonneg _)

/-- Every multiplication direction has the expected derivative
along any of the physical groups on the common domain. -/
theorem mode_compatible (n : ℕ) (g : Flow Packet) :
    Compatible g (mode n).gen := by
  obtain ⟨M,_,hM⟩ := mode_bound n
  let L := ((mode n).gen.mkContinuous M hM).restrictScalars ℝ
  intro v t
  rw [g.commutes]
  exact L.hasFDerivAt.comp_hasDerivAt _ (g.velocity v t)

/-- The generator of an individual flow differentiates its own orbit. -/
theorem own_generator (g : Flow Packet) : Compatible g g.gen := by
  intro v t
  simpa only [g.commutes] using g.velocity (g.gen v) t

/-- Every basis direction has strong derivatives along each
individual pulse, despite the failure of (4) on this example. -/
theorem basis_test (g : Flow Packet) (hg : g ∈ pair) (i : ℕ) : direction i ∈ tests g := by
  have ht : total.gen ∈ tests g := mode_compatible 0 g
  have ha : g.gen ∈ tests g := own_generator g
  match i with
  | 0 =>
    change drift.gen ∈ tests g
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ha
    simpa only [total_sum,add_sub_cancel_right] using (tests back).sub_mem ht ha
  | 1 =>
    change back.gen ∈ tests g
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · simpa only [total_sum,add_sub_cancel_left] using (tests drift).sub_mem ht ha
    exact ha
  | n+2 => exact mode_compatible (n+1) g

/-- A bracket of the exact generator with any basis direction
lies in the span of just its first potential derivative. -/
theorem total_first (i : ℕ) :
    ∃ c : ℝ, ad total.gen (direction i) = c • (mode 1).gen := by
  match i with
  | 0 =>
    refine ⟨-1,?_⟩
    change ad total.gen drift.gen = _
    rw [skew_ad,total_sum,map_add,ad_self,zero_add,first_mode,neg_one_smul]
  | 1 =>
    refine ⟨1,?_⟩
    change ad total.gen back.gen = _
    rw [skew_ad,total_sum,map_add,ad_self,add_zero,skew_ad,first_mode,neg_neg,one_smul]
  | n+2 =>
    exact ⟨0,by rw [zero_smul]; exact modes_commute 0 (n+1)⟩

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
