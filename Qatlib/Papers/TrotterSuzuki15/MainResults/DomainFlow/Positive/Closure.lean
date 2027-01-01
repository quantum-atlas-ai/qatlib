/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Failure
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The countable real Lie span in the strict-positivity example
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

/-- A countable list of actual groups generating the real
commutator algebra. The first two are the allowed factors. -/
def family : ℕ → Flow Packet
  | 0 => drift
  | 1 => reversePulse
  | n+2 => waves (n+1)

/-- The generating operators on the shared inner product domain. -/
def symbol (n : ℕ) := (family n).gen

/-- Their real span as algebraic operators on the domain. -/
def span := Submodule.span ℝ (Set.range symbol)

/-- Membership of every specified direction in this span. -/
theorem symbol_mem (i : ℕ) : symbol i ∈ span := Submodule.subset_span (Set.mem_range_self i)

/-- The real span contains every positive derivative direction. -/
theorem derivative_mem (i : ℕ) : (waves (i+1)).gen ∈ span := symbol_mem (i+2)

/-- Brackets between the indicated directions stay in their
real span, in both possible orders. -/
theorem bracket_mem (i j : ℕ) : ad (symbol i) (symbol j) ∈ span := by
  have ht (j : ℕ) : ad drift.gen (waves (j+1)).gen ∈ span := by
    rw [advance];exact derivative_mem (j+1)
  have hr (j : ℕ) : ad reversePulse.gen (waves (j+1)).gen ∈ span := by
    rw [retreat];exact span.neg_mem (derivative_mem (j+1))
  match i,j with
  | 0,0 | 1,1 => rw [ad_self];exact span.zero_mem
  | 0,1 => change ad drift.gen reversePulse.gen ∈ span;rw [cross];exact derivative_mem 0
  | 1,0 =>
    change ad reversePulse.gen drift.gen ∈ span
    rw [skew_ad,cross];exact span.neg_mem (derivative_mem 0)
  | 0,j+2 => exact ht j
  | 1,j+2 => exact hr j
  | i+2,0 => rw [skew_ad];exact span.neg_mem (ht i)
  | i+2,1 => rw [skew_ad];exact span.neg_mem (hr i)
  | i+2,j+2 =>
    change ad (waves (i+1)).gen (waves (j+1)).gen ∈ span
    rw [commute];exact span.zero_mem

/-- Real linear combinations remain closed under the actual
operator commutator. -/
theorem lie_closed {A B : Operator Packet} (ha : A ∈ span) (hb : B ∈ span) :
    ad A B ∈ span := by
  have hm (i : ℕ) : span ≤ span.comap (ad (symbol i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact bracket_mem i j
  have hn : span ≤ span.comap (ad A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ad A (symbol j) ∈ span
    rw [skew_ad]
    exact span.neg_mem (hm j ha)
  exact hn hb

/-- The active pair is linearly independent over the reals.
Otherwise its measured double commutator would be zero. -/
theorem active_independent : LinearIndepOn ℝ symbol {0,1} := by
  have he : ad (symbol 0) (symbol 1) ≠ 0 := by
    intro he
    have hz : (waves 2).gen = 0 := by
      rw [← advance 1,← cross]
      change ad (symbol 0) (ad (symbol 0) (symbol 1)) = _
      rw [he,map_zero]
    have hp : ‖(waves 2).gen ((waves 0).act 0 mixed)‖ = scale := observed 0 0
    rw [hz,LinearMap.zero_apply,norm_zero] at hp
    norm_num [scale] at hp
  have h₀ : symbol 0 ≠ 0 := by
    intro hz
    apply he
    rw [hz,skew_ad,map_zero,neg_zero]
  apply (linearIndepOn_pair_iff symbol (by decide : (0:ℕ) ≠ 1) h₀).mpr
  intro a ha
  apply he
  rw [← ha,map_smul,ad_self,smul_zero]

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
