/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.DegreePhase
public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.Amplification.NativeMinimumAmplificationComparison
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# The minimum-degree primitive

[ApersEtAl22], Lemma 4.11, applies the Durr–Hoyer table minimum
algorithm to vertex degrees. The physical comparison uses the
singleton-cut phase circuit. Independent charged runs amplify
the success of the existing table-search law.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.GraphQuery.CoherentCutOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LinearLearning.ConcisePipeline (CostedLaw)

namespace Qatlib.Papers.StarCut22.MainResults

/-- The table searched for a minimum consists of the natural vertex degrees. -/
def vertexDegreeTable {n : ℕ} (g : WeightedGraph (Fin n)) : Fin n → ℕ :=
  adjacencyResponse g Finset.univ

/-- The exact comparison on a simple graph marks the vertices
whose degree is below the current threshold. -/
theorem simple_degree_threshold {n : ℕ} (g : WeightedGraph (Fin n))
    (hsimple : ∀ u v, g.weight u v ≤ 1) (threshold : ℕ) (v : Fin n) :
    let encode := fun k : ℕ => (k : ZMod (n * n + 1))
    let mark := fun _ : Fin n => fun y : ZMod (n * n + 1) => decide (y.val < threshold)
    Run (addressedCut encode g) (degreeComparison mark) (Ket (v, ∅, 0)) =
      (if vertexDegreeTable g v < threshold then (-1 : ℂ) else 1) • Ket (v, ∅, 0) := by
  dsimp only
  rw [degree_comparison_readout]
  simp only [simple_degree_codec n g hsimple v, decide_eq_true_eq, vertexDegreeTable]
  funext q
  by_cases h : q = ((v, ∅, 0) : DegreeRegisters (Fin n) (ZMod (n * n + 1)))
  · by_cases ht : adjacencyResponse g Finset.univ v < threshold <;>
      simp [Qatlib.Foundations.PureStateMath.Ket, h, ht]
  · simp [Qatlib.Foundations.PureStateMath.Ket, h]

/-- The number of repetitions giving inverse-vertex-count failure. -/
def degreeSearchRuns (n : ℕ) : ℕ := Nat.clog 2 n + 1

/-- The amplified charged minimum-search law, specialized to vertex degrees. -/
noncomputable def degreeSearchLaw {n : ℕ} (g : WeightedGraph (Fin n)) (hn : 0 < n) :
    PMF (Fin n × ℕ) :=
  independentRunsLaw (vertexDegreeTable g) hn (degreeSearchRuns n)

/-- The failure probability for the degree table is at most `1/n`.
Failure means the returned vertex does not attain the graph's minimum degree. -/
theorem degree_search_failure {n : ℕ} (g : WeightedGraph (Fin n)) (hn : 0 < n) :
    (CostedLaw.event (degreeSearchLaw g hn) (chargedFailureEvent (vertexDegreeTable g))).toReal ≤
      1 / (n : ℝ) := by
  have hruns : 0 < degreeSearchRuns n := Nat.succ_pos _
  rw [degreeSearchLaw, independent_runs_failure_real (vertexDegreeTable g) hn _ hruns]
  have hs := charged_initial_success_half (vertexDegreeTable g) hn
  have hle := (chargedInitialSuccess_bounds (vertexDegreeTable g) hn (chargedBudget n)).2
  have hnPow : n ≤ 2 ^ degreeSearchRuns n :=
    (Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  calc
    _ ≤ (1 / 2 : ℝ) ^ degreeSearchRuns n := pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith) _
    _ = 1 / (2 : ℝ) ^ degreeSearchRuns n := by rw [div_pow, one_pow]
    _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast hnPow)

/-- Pay for up to two cut calls per charged comparison, one degree read
per charged unit, and two extra reads per independent run. -/
noncomputable def degreeSearchCutBudget (n : ℕ) : ℕ :=
  degreeSearchRuns n * (3 * chargedBudget n + 2)

/-- The degree search has a square-root cut budget times the explicit
logarithmic repetition count. -/
theorem degree_search_cut_budget (n : ℕ) (hn : 0 < n) :
    let C := 4 * ((45 / 2 : ℝ) + (112 / 5 : ℝ) / (Real.log 2)^2) + 1
    (degreeSearchCutBudget n : ℝ) ≤ (3 * C + 2) * (degreeSearchRuns n : ℝ) * Real.sqrt n := by
  dsimp only
  have hroot : (1 : ℝ) ≤ Real.sqrt n := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by exact_mod_cast hn)
  have hB := chargedBudget_le_sqrt n hn
  have hstep : (3 : ℝ) * chargedBudget n + 2 ≤
      (3 * (4 * ((45 / 2 : ℝ) + (112 / 5 : ℝ) / (Real.log 2)^2) + 1) + 2) * Real.sqrt n := by
    nlinarith only [hroot, hB]
  simp only [degreeSearchCutBudget, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  calc
    _ ≤ _ * ((3 * (4 * ((45 / 2 : ℝ) + (112 / 5 : ℝ) / (Real.log 2)^2) + 1) + 2) * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
    _ = _ := by ring

end Qatlib.Papers.StarCut22.MainResults
