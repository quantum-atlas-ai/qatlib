/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Record
import Mathlib.Data.List.MinMax

@[expose] public section

/-!
# Extracting an observed assignment by an integer scan
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Real (log exp sqrt)

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist Physical

variable {n D d r : ℕ} {A : E3Instance n}

/-- Row-major traversal of the sample table. -/
def scan (ω : Table n d r) : List (Basis n) :=
  (List.finRange _).flatMap fun i => (List.finRange _).map (ω i)

/-- Keep the first assignment of maximal integer score. An empty record
has a default value which is never used in the success theorem. -/
def output (A : E3Instance n) (ω : Table n d r) : Basis n :=
  ((scan ω).argmax A.satisfiedCount).getD (fun _ => false)

/-- A string is in the scan precisely when it was observed. -/
theorem mem_scan (ω : Table n d r) (x : Basis n) :
    x ∈ scan ω ↔ ∃ i j, ω i j = x := by
  simp [scan,List.mem_flatMap]

/-- The returned assignment is an actual observation and has at least
as many satisfied clauses as every observation in this very record. -/
theorem selected (A : E3Instance n) (hr : 0 < r) (ω : Table n d r) :
    (∃ i j, ω i j = output A ω) ∧
    ∀ i j, A.satisfiedCount (ω i j) ≤ A.satisfiedCount (output A ω) := by
  have h (i j) : ω i j ∈ scan ω := (mem_scan ω _).mpr ⟨i,j,rfl⟩
  have hu : output A ω ∈ (scan ω).argmax A.satisfiedCount := by
    unfold output
    cases e : (scan ω).argmax A.satisfiedCount with
    | none =>
      have h₀ := h 0 ⟨0,hr⟩
      rw [List.argmax_eq_none.mp e] at h₀
      contradiction
    | some v => simp
  exact ⟨(mem_scan ω _).mp (List.argmax_mem hu), fun i j => List.le_of_mem_argmax (h i j) hu⟩

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
