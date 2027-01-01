/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Symmetry
public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.ActualWindows

@[expose] public section

/-!
# Strict windows of Theorems 5 and 6 and Corollary 2 for the original Count execution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.InstrumentCore.Measurement
open Finset

variable {N P : ℕ}

open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical
open Qatlib.Concepts.AEMeanReadout.RankOneSubspace

/-- Step 6 multiplies the squared sine of the folded frequency by the domain size. -/
def result (N : ℕ) (z : Fin P) : ℝ := N * foldedEstimate P z

/-- Theorem 5 including zero marked addresses. The two prepares may both be Walsh
gates when the domain size and precision are powers of two. -/
theorem theorem5 (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (ht : (sourceMarked F).card ≤ N / 2) (hP : 4 ≤ P) :
    QueryCount (program V U) = P ∧
      8 / Real.pi ^ 2 ≤ chance (sample V U F) (fun z =>
        |result N z - (sourceMarked F).card| <
          2 * Real.pi / P * Real.sqrt ((sourceMarked F).card * (N : ℝ)) +
            Real.pi ^ 2 / P ^ 2 * N) := by
  refine ⟨(program_spec V U F).1, ?_⟩
  rw [sample_eq]
  simp only [result, foldedEstimate_eq]
  exact source_theorem5_approximate_counting N P F U.pos ht hP

/-- Corollary 2 on each admissible integer grid satisfying `P = c√N`. -/
theorem corollary2 (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (ht : (sourceMarked F).card ≤ N / 2) (hP : 4 ≤ P)
    (c : ℝ) (hc : 0 < c) (hPc : (P : ℝ) = c * Real.sqrt N) :
    (QueryCount (program V U) : ℝ) = c * Real.sqrt N ∧
      8 / Real.pi ^ 2 ≤ chance (sample V U F) (fun z =>
        |result N z - (sourceMarked F).card| <
          2 * Real.pi / c * Real.sqrt (sourceMarked F).card + Real.pi ^ 2 / c ^ 2) := by
  refine ⟨by rw [(program_spec V U F).1, hPc], ?_⟩
  rw [sample_eq]
  simp only [result, foldedEstimate_eq]
  exact (source_corollary2_fixed_budget N P F c U.pos ht hc hPc hP).2

/-- Theorem 6 uses the actual preparation `A` in Step 1 and in the iterate. The source
reflection acts on the single full input label `j`. The clock preparation is unchanged. -/
theorem theorem6 {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (V : Preparation P) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (F : I → Bool) (hP : 4 ≤ P) :
    let a := MeasureProb (preparedAAState A j) (sourceMarked F)
    QueryCount (word V.gate A j) = P ∧
      8 / Real.pi ^ 2 ≤ chance (clock V.unitary hA V.index j F)
        (fun z => |foldedEstimate P z - a| <
          2 * Real.pi / P * Real.sqrt a + Real.pi ^ 2 / P ^ 2) := by
  intro a
  refine ⟨(resources V.pos V.gate A j V.unitary hA).1, ?_⟩
  simp only [chance, foldedEstimate_eq, clock_law]
  exact theorem6AmplitudeEstimation I P A j (sourceMarked F) hA hP

/-- At a legal final grid above the source threshold, nearest-integer rounding is exact
on the strict half-window. This result prescribes no way of learning `t`. -/
theorem final_grid (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (ht : (sourceMarked F).card ≤ N / 2) (hP : 4 ≤ P) (hp : 0 < (sourceMarked F).card)
    (hg : Real.pi * (2 + Real.sqrt 6) * Real.sqrt ((sourceMarked F).card * (N : ℝ)) < P) :
    8 / Real.pi ^ 2 ≤ chance (sample V U F) (fun z => roundedCount N P z = (sourceMarked F).card) := by
  rw [sample_eq]
  have hb := source_theorem5_half_window N P F U.pos ht hP hp hg
  exact le_trans hb (subevent _ (fun z hz => roundedCount_exact N P _ z hz))

end Qatlib.Papers.QCounting98.MainResults.Count
