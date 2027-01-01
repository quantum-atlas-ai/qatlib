/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Precision
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A single good set valid for every admissible input rounding

The set of true inputs is fixed independently of the supplied
precision errors. Conditional on any such input the algorithm
reads an integer code, draws mb fair bits and runs its quantum
experiment at the corresponding grid weights.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid

open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {m N : ℕ} {B δ : ℝ} (hB : 0 < B) (hN : 0 < N)

/-- The guarantee pays a fixed factor sixteen on the outer error.
The lower bound 3/4 includes the rounding coins and all subsequent
measurements under the rounded coefficients. -/
theorem robust (M : Fin m → Measure (Input B)) [∀ i, IsProbabilityMeasure (M i)]
    (E : (Fin m → Fin (N+1)) → Prop) [DecidablePred E]
    (f : (Fin m → Input B) → (Fin m → Fin (N+1)) → ℝ) (hf : ∀ w z, 0 ≤ f w z)
    (hg : ∀ w z, E z → 0 < (sample hB hN w).prob z → 1-1/16 ≤ f w z)
    (hE : 1-δ ≤ eventMass (independentSampleLaw fun i => rounded hB hN (M i)) E) :
    ∃ G : Set (Fin m → Input B), MeasurableSet G ∧ 1-16*δ ≤ (Measure.pi M).real G ∧
      ∀ w ∈ G, ∀ q : Fin m → Code N (bits m N), (∀ i, accurate (q i) (w i)) →
        3/4 ≤ (coins m (bits m N)).expect (fun s => f w (draw q s)) := by
  let G := {w | (1:ℝ)-1/16 ≤ eventMass (sample (m := m) hB hN w) E}
  refine ⟨G,?_,?_,?_⟩
  · exact measurableSet_le measurable_const
      (Mixture.measurable_event (fun _ => law hB hN) (fun _ => regular_law hB hN) E)
  · exact le_trans (le_of_eq (by ring)) (typical hB hN M E (by norm_num : (0:ℝ) < 1/16) hE)
  · intro w hw q hq
    have he : 1-1/16 ≤ eventMass (sample hB hN w) E := hw
    exact le_trans (by linarith only [precision m N])
      (transfer hB hN hq E (f w) (hf w) (by norm_num : (0:ℝ) ≤ 1-1/16) (hg w) he)

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid
