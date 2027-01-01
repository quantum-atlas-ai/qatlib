/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.SearchStopping.UnknownCount.SearchSourceFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Verified search traces and the actual data-lookup clock
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Strike

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount


/-- Use the paper's geometric growth parameter 6/5. Only the original
table size is available to the schedule. -/
def sizes (N : ℕ) := SourceSizes (Fintype.card (Fin N)) (6/5)

abbrev Trace (N : ℕ) := TerminalTrace (Fin N) (sizes N)

/-- Probability mass of an actual search ending on the indicated verified
index. The trace includes every earlier failed attempt. -/
def weight (A : Finset (Fin N)) (x : Trace N) := TerminalMass A (sizes N) x

/-- Two lookups per Grover iteration plus one verification of each attempt. -/
def time (x : Trace N) := SourceLookupClock (sizes N) x

/-- The cap can be applied before an attempted lookup. No terminal trace
of cost at most B can stop at attempt index B or later. -/
theorem index_lt {x : Trace N} (B : ℕ) (hx : time x ≤ B) : x.1 < B := by
  unfold time SourceLookupClock at hx
  omega

/-- This finite set depends only on N and the cutoff B. -/
def early (N B : ℕ) : Finset (Trace N) :=
  ((Finset.range B).sigma fun n => (Finset.univ : Finset (TerminalStage (Fin N) (sizes N) n))).filter
    (fun x => time x ≤ B)

theorem mem_early {B : ℕ} {x : Trace N} : x ∈ early N B ↔ time x ≤ B := by
  rw [early,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr (index_lt B h),Finset.mem_univ _⟩,h⟩⟩

/-- This applies also if no marked item remains. -/
theorem verified (hN : 0 < N) (A : Finset (Fin N)) (x : Trace N) :
    0 ≤ weight A x ∧ (TerminalOutput x ∉ A → weight A x = 0) := by
  have hn : 0 < Fintype.card (Fin N) := by simpa
  have hm : ∀ n, 0 < sizes N n := (search_source_schedule_laws _ hn (6/5) (by norm_num)).2.1
  exact (search_terminal_stage_law hn A _ hm x.1).1 x.2

/-- Positive remaining count ensures almost-sure termination with no cap. -/
theorem total (A : Finset (Fin N)) (hA : 0 < A.card) : HasSum (weight A) 1 := by
  have h := (search_source_terminal_law_nonempty (6/5) (by norm_num) (by norm_num) A hA).1
  exact h

/-- Uniform full-trace mean charge for every nonempty remaining set,
including completely marked tables. -/
theorem mean (A : Finset (Fin N)) (hA : 0 < A.card) :
    ∃ q : ℝ, HasSum (fun x : Trace N => weight A x * time x) q ∧
      q ≤ 19 * (sqrt N / sqrt A.card) := by
  have h := search_source_terminal_lookup_cost (6/5) (by norm_num) (by norm_num) A hA
  obtain ⟨q,hq,_,hu⟩ := h
  refine ⟨q,hq,?_⟩
  rw [Fintype.card_fin,Real.sqrt_div (by positivity)] at hu
  norm_num [SourcePhaseConstant] at hu
  exact hu

end Qatlib.Papers.QSearchBoyer98.MainResults.Strike
