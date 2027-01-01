/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Controlled
public import Qatlib.Papers.QSearchBoyer96.MainResults.ActualSearch
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact fetch counts for ordinary Grover iterations on a value table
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


open Qatlib.Concepts.SearchStopping.KnownCount

/-- A word accessing an unknown table with a public comparison value. -/
def search (I : Type) [Fintype I] [DecidableEq I] (v : BitVec b) (j : ℕ) :=
  compile (fun (_ : I) w => decide (w = v)) (GroverCircuit I j)

/-- This compilation realizes the standard oracle phase for the table. -/
theorem predicate (T : I → BitVec b) (v : BitVec b) :
    PhaseOracle (fun i => decide (T i = v)) = SetOracle (hits T v) := by
  simp [SetOracle,member]

/-- Actual queries made by this implementation. Other access models may have
different costs. Comparison and diffusion each count one fixed
matrix gate per iteration. -/
theorem search_counts (h : 0 < Fintype.card I) (v : BitVec b) (j : ℕ) :
    IsUnitaryCircuit (search I v j) ∧ QueryCount (search I v j) = 2*j ∧
      GateCount (search I v j) = 2*j := by
  have hg : GateCount (GroverCircuit I j) = j := by
    rw [GroverCircuit,gateCount_repeatCircuit,
      show GateCount (GroverStep I) = 1 from rfl,mul_one]
  unfold search
  obtain ⟨hq,hg'⟩ := counts (fun (_ : I) w => decide (w = v)) (GroverCircuit I j)
  rw [hq,hg',queryCount_groverCircuit,hg]
  exact ⟨unitary _ _ (isUnitaryCircuit_groverCircuit h j),rfl,by ring⟩

/-- The lookup-based word has exactly the original success law. -/
theorem search_success (h : 0 < Fintype.card I) (T : I → BitVec b) (v : BitVec b)
    (θ : ℝ) (hθ : (Real.sin θ)^2 = ((hits T v).card:ℝ)/Fintype.card I)
    (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ≠ 0) (j : ℕ) :
    MeasureProb (Run (fetch T) (search I v j) (clean b (Uniform I)))
      (hits T v ×ˢ Finset.univ) =
      (Real.sin ((2*(j:ℝ)+1)*θ))^2 := by
  rw [search,probability,predicate]
  exact (actual_grover_queries_and_success h (hits T v) θ hθ hs hc j).2.2

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
