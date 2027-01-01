/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Round
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Joint law for fresh, adaptively sized counting experiments
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath

/-- The type of the second label depends on the measured first one. -/
abbrev Pair (N : ℕ) (c : ℝ) := Σ z : Fin (first N c), Fin (nextSize N c z)

/-- The initial register admits the counted experiment. -/
theorem start (N : ℕ) (c : ℝ) : 2 ≤ first N c := two_le _

/-- Complete law on the finite tree of two-pass measurement histories.
Each branch uses a new preparation and its own conditional register. -/
def pairLaw (hN : 0 < N) (S : Finset (Fin N)) (c : ℝ) : FinDist (Pair N c) where
  prob p := (law hN S (start N c)).prob p.1 *
    (law hN S (sizes N c p.1).2).prob p.2
  nonneg p := mul_nonneg ((law hN S (start N c)).nonneg _)
    ((law hN S (sizes N c p.1).2).nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (law hN S (start N c)).sum_one
    refine Finset.sum_congr rfl fun z _ => ?_
    change (∑ w : Fin (nextSize N c z),
      (law hN S (start N c)).prob z * (law hN S (sizes N c z).2).prob w) = _
    rw [← Finset.mul_sum, (law hN S (sizes N c z).2).sum_one, mul_one]

/-- The probability of each history is exactly the product of the
physical register marginals for those two executions. -/
theorem pair_born (hN : 0 < N) (S : Finset (Fin N)) (c : ℝ) (p : Pair N c) :
    (pairLaw hN S c).prob p =
      MeasureProb (sourceCountingOutput N (first N c) hN (start N c) S) {q | q.1 = p.1} *
      MeasureProb (sourceCountingOutput N (nextSize N c p.1) hN
        (sizes N c p.1).2 S) {q | q.1 = p.2} := by
  change (law hN S (start N c)).prob p.1 * (law hN S (sizes N c p.1).2).prob p.2 = _
  rw [born, born]

/-- The joint one-bin event retains the dependence of the second grid on
the first label throughout the probability calculation. -/
def pairClose (N t : ℕ) (c : ℝ) : Finset (Pair N c) :=
  (close (first N c) (phase N t)).sigma fun z =>
    close (nextSize N c z) (phase N t)

/-- Uniform conditional lower bounds multiply without assuming the two
register labels have a fixed product law. -/
theorem pair_mass (hN : 0 < N) (S : Finset (Fin N)) (c : ℝ) :
    (8/pi^2)^2 ≤ ∑ p ∈ pairClose N S.card c, (pairLaw hN S c).prob p := by
  have ha : 0 ≤ 8/pi^2 := by positivity
  rw [pairClose,Finset.sum_sigma,sq]
  refine (mul_le_mul_of_nonneg_right (close_mass hN S (start N c)) ha).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  change _ ≤ ∑ w ∈ close (nextSize N c z) (phase N S.card),
    (law hN S (start N c)).prob z * (law hN S (sizes N c z).2).prob w
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (close_mass hN S (sizes N c z).2)
    ((law hN S (start N c)).nonneg _)

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
