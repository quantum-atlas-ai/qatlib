module

public import Qatlib.Papers.ZetaDqpt25.MainResults.Normalization

/-! # Strict regression for the zero-time probe normalization -/

public section

set_option autoImplicit false
set_option warningAsError true

open Filter
open scoped Topology
open Qatlib.Papers.ZetaDqpt25.MainResults

namespace QatlibTests.ZetaDqpt25

/-- Each physical finite cutoff has strictly negative coherence and the exact scaling identity. -/
theorem finite_cutoffs (N : ℕ) (hN : 0 < N) :
    midpointCoherence N < 0 ∧
      midpointPartition N * midpointCoherence N = midpointNumerator N :=
  ⟨midpoint_coherence_neg N hN, midpoint_rescale N hN⟩

/-- The unscaled limit can vanish with a uniformly negative finite numerator and a nonzero scaled limit. -/
theorem different_limits :
    (∀ N : ℕ, Real.sqrt (N : ℝ) ≤ midpointPartition N) ∧
      (∀ N : ℕ, 0 < N → -1 ≤ midpointNumerator N ∧
        midpointNumerator N ≤ -(1 - midpointWeight 1)) ∧
      Tendsto midpointCoherence atTop (𝓝 0) ∧
      ∃ A : ℝ, A < 0 ∧ Tendsto (fun N ↦ midpointPartition N * midpointCoherence N) atTop (𝓝 A) :=
  ⟨sqrt_le_midpoint_partition,
    fun N hN ↦ ⟨(midpoint_numerator_bounds N hN).1, (midpoint_numerator_bounds N hN).2.1⟩,
    midpoint_distinct_limits⟩

end QatlibTests.ZetaDqpt25
