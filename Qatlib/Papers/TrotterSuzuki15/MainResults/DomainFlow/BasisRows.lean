/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Directions
import Mathlib.Tactic.IntervalCases
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No finite Lie closure for the genuine gauge example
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



/-- Reversing two bracket inputs changes its sign. -/
theorem skew_ad (A B : Operator Packet) : ad A B = -ad B A := (neg_sub _ _).symm

/-- Repeated directions give zero bracket. -/
theorem ad_self (A : Operator Packet) : ad A A = 0 := sub_self _

/-- Only one direction occurs in any nonzero bracket, with
coefficient of absolute value one. The largest index can increase
by at most one. -/
theorem one_row (i j : ℕ) :
    ∃ k : ℕ, k ≤ max i j + 1 ∧ ∃ a : ℝ, |a| ≤ 1 ∧
      ad (direction i) (direction j) = a • direction k := by
  match i,j with
  | 0, 0 => exact ⟨0,by decide,0,by norm_num,by rw [zero_smul,ad_self]⟩
  | 0, 1 => exact ⟨2,by decide,1,by norm_num,by rw [one_smul]; exact first_mode⟩
  | 1, 0 => exact ⟨2,by decide,-1,by norm_num,by rw [neg_one_smul,skew_ad]; exact congrArg Neg.neg first_mode⟩
  | 1, 1 => exact ⟨0,by decide,0,by norm_num,by rw [zero_smul,ad_self]⟩
  | 0, n+2 => exact ⟨n+3,by omega,1,by norm_num,by rw [one_smul]; exact next_mode (n+1)⟩
  | 1, n+2 => exact ⟨n+3,by omega,-1,by norm_num,by rw [neg_one_smul]; exact opposite_mode (n+1)⟩
  | n+2, 0 => exact ⟨n+3,by omega,-1,by norm_num,by
      rw [neg_one_smul,skew_ad]; exact congrArg Neg.neg (next_mode (n+1))⟩
  | n+2, 1 => exact ⟨n+3,by omega,1,by norm_num,by
      rw [one_smul,skew_ad,neg_eq_iff_eq_neg]; exact opposite_mode (n+1)⟩
  | m+2, n+2 => exact ⟨0,by omega,0,by norm_num,by
      rw [zero_smul]; exact modes_commute (m+1) (n+1)⟩

/-- The span of the first n directions. -/
def initial (n : ℕ) := hull (fun i : Fin n => direction i.val)

/-- Earlier indices are already in this span. -/
theorem initial_member {i n : ℕ} (hi : i < n) : direction i ∈ initial n :=
  hull_mem (fun j : Fin n => direction j.val) ⟨i,hi⟩

/-- A dependence at index n ≥ 2 would close the first n directions
under every bracket. This would contradict the finite Lie theorem. -/
theorem no_closure {n : ℕ} (hn : 2 ≤ n) : direction n ∉ initial n := by
  intro h
  let H := fun i : Fin n => direction i.val
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hm (i j : Fin n) : ad (H i) (H j) ∈ hull H := by
    obtain ⟨k,hk,a,_,he⟩ := one_row i.val j.val
    unfold H
    rw [he]
    apply Submodule.smul_mem
    rcases (show k ≤ n by omega).eq_or_lt with rfl|hkn
    · exact h
    exact initial_member hkn
  have hr (i j : Fin n) : ∃ c : Fin n → ℝ,
      ∑ k, c k • H k = ad (H i) (H j) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hm i j)
  choose γ he using hr
  apply no_finite H γ
  refine ⟨?_,fun i => (basisFlow i.val).skew,fun i j => (he i j).symm,pair_sum⟩
  intro f hf
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact ⟨⟨0,by omega⟩,rfl⟩
  exact ⟨⟨1,by omega⟩,rfl⟩

/-- The first bracket is genuinely nonzero. Vanishing is specific
to the measured orbit, not an operator identity. -/
theorem noncommuting : ad (direction 0) (direction 1) ≠ 0 := by
  intro he
  apply no_closure (n := 2) le_rfl
  have hh : direction 2 = 0 := first_mode.symm.trans he
  rw [hh]
  exact (initial 2).zero_mem

/-- No basis direction is a real linear combination of earlier ones. -/
theorem new_direction (n : ℕ) : direction n ∉ initial n := by
  by_cases h : 2 ≤ n
  · exact no_closure h
  have hh : ∀ k ≤ 1, initial k ≤ LinearMap.ker (ad (direction 0)) := by
    intro k hk
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ad (direction 0) (direction i.val) = 0
    rw [show i.val = 0 by omega]
    exact ad_self _
  intro he
  interval_cases n
  · have hz : direction 0 = 0 := by
      simpa [initial,hull] using he
    apply noncommuting
    rw [hz]
    simp [ad]
  exact noncommuting (hh 1 le_rfl he)

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
