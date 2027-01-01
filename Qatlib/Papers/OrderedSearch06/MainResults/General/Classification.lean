/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Elementary
public import Qatlib.Papers.OrderedSearch06.MainResults.Five.Feasible
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The least exact budget for every list of size at most 5001
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

/-- The exact budget on the interval through the certified five-query
size. The value outside that interval is not used as an upper bound. -/
def cost (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n ≤ 2 then 1 else if n ≤ 6 then 2
    else if n ≤ 56 then 3 else if n ≤ 605 then 4 else 5

/-- Any budget shorter than the tabulated minimum is excluded, even
on sizes beyond 5001 where the exact value may be larger. -/
theorem minimum [NeZero n] (h : PaperSDP n k) : cost n ≤ k := by
  unfold cost
  by_cases hk : k < 5
  · interval_cases k
    · have := (small.1).mp h
      simp [this]
    · have := (small.2).mp h
      split_ifs <;> omega
    · have : n ≤ 6 := (size_iff (k := 2) (by decide)).mp h
      split_ifs <;> omega
    · have : n ≤ 56 := (size_iff (k := 3) (by decide)).mp h
      split_ifs <;> omega
    · have : n ≤ 605 := (size_iff (k := 4) (by decide)).mp h
      split_ifs <;> omega
  · split_ifs <;> omega

/-- A witness for each of the six ranges, using arrays on the
original list size, obtained by exact restriction when needed. -/
theorem attained [NeZero n] (hn : n ≤ 5001) : PaperSDP n (cost n) := by
  unfold cost
  split
  · exact small.1.mpr (by omega)
  split
  · exact small.2.mpr (by omega)
  split
  · exact shorter (by omega) Three.six
  split
  · exact shorter (by omega) Three.feasible
  split
  · exact shorter (by omega) Four.feasible
  · exact shorter hn Five.feasible

/-- Exact feasibility in the source's original, unrestricted
orthogonal-state model for every positive list size up to 5001. -/
theorem budget [NeZero n] (hn : n ≤ 5001) :
    EquationSeven n k ↔ cost n ≤ k :=
  ⟨fun h => minimum (of_seven h),fun h => to_seven (longer h (attained hn))⟩

/-- This least budget is witnessed by a translation-invariant solution. -/
theorem optimum [NeZero n] (hn : n ≤ 5001) :
    IsLeast {k : ℕ | EquationSeven n k} (cost n) ∧ PaperInvariantAlgorithm n (cost n) :=
  ⟨⟨(budget hn).mpr le_rfl,fun _ h => (budget hn).mp h⟩,
    (invariant_algorithm_iff_paper_sdp n _).mpr (attained hn)⟩

/-- The lower bound also holds in every finite-dimensional workspace
with an arbitrary address per basis label and disjoint success events. -/
theorem workspace [NeZero n] [Fintype ι] [DecidableEq ι]
    (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    {E : Fin n → Finset ι} (hd : Separated E) :
    FixedSpaceQueryLowerBound (oracle a s) E 0 (cost n) := by
  refine ⟨⟨le_rfl,zero_lt_one⟩,oracle_unitary a hs,?_⟩
  intro C ψ hu hp hsol
  exact minimum (necessary a hs hd
    ⟨⟨le_rfl,zero_lt_one⟩,oracle_unitary a hs,C,ψ,hu,hp,le_rfl,hsol⟩)

end Qatlib.Papers.OrderedSearch06.MainResults.General
