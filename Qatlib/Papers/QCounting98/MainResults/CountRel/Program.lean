/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Amplification
public import Qatlib.Papers.QCounting98.MainResults.CountRel.Transition
public import Qatlib.Papers.QCounting98.MainResults.Repetition.Accuracy

@[expose] public section

/-!
# The literal dyadic loop and the first-stop distribution of CountRel
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

/-- One stage consists of `2r+1` independent Walsh-clock Count runs. -/
def pilots (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    FinDist (Fin (2 * pairs N + 1) → Fin (grid i)) :=
  batch (sample (walsh (i+2)) U F) (pairs N)

/-- Conditional probability of exiting at stage `i`. Fresh records are drawn at each stage. -/
def fire (U : Preparation N) (F : Fin N → Bool) (i : ℕ) : ℝ :=
  chance (pilots U F i) (fires (pairs N))

/-- Product of the prior continuation probabilities. In particular `reach U F 0 = 1`. -/
def reach (U : Preparation N) (F : Fin N → Bool) (i : ℕ) : ℝ :=
  ∏ k ∈ range i, (1 - fire U F k)

/-- Unconditional probability of the first stop being at stage `i`. -/
def stop (U : Preparation N) (F : Fin N → Bool) (i : ℕ) : ℝ :=
  reach U F i * fire U F i

/-- For a power-of-two multiplier, the final clock uses the source Walsh transform. -/
def finalWalsh (d i : ℕ) : Preparation (2 ^ d * grid i) :=
  (show 2 ^ (d + (i+2)) = 2 ^ d * grid i by rw [pow_add]; rfl) ▸ walsh (d + (i+2))

/-- Positive integral multipliers admit a final positive Fourier preparation as well. -/
def finalFourier (hc : 1 ≤ c) (i : ℕ) : Preparation (c * grid i) :=
  fourier _ (Nat.mul_pos hc (by have := grid_valid i; omega))

/-- Final fresh measurement at precision exactly `cP`, with a numerical response in Step 6. -/
def lastChance (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (E : ℝ → Prop) (i : ℕ) : ℝ :=
  chance (sample (V i) U F) (fun z => E (result N z))

/-- Joint output mass on the first-stop event at one stage. -/
def branch (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (E : ℝ → Prop) (i : ℕ) : ℝ :=
  stop U F i * lastChance V U F E i

/-- Sum over all finite stopping histories. Its normalization is proved at positive counts. -/
def output (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (E : ℝ → Prop) : ℝ :=
  ∑' i, branch V U F E i

/-- The probability of firing is the one already derived for the median. -/
theorem fire_eq (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    fire U F i = rate (walsh (i+2)) U F (pairs N) := rfl

/-- The conditional exit mass lies in the unit interval. -/
theorem fire_bounds (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    0 ≤ fire U F i ∧ fire U F i ≤ 1 :=
  rate_bounds (walsh (i+2)) U F (pairs N)

/-- Continuing to the next iteration multiplies the current reach by the actual
probability of no stop. -/
theorem reach_next (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    reach U F (i+1) = reach U F i * (1 - fire U F i) := prod_range_succ _ _

/-- The probability of entering each stage lies in the unit interval. -/
theorem reach_bounds (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    0 ≤ reach U F i ∧ reach U F i ≤ 1 := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    rw [reach_next]
    have h := fire_bounds U F i
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr h.2),
      (mul_le_of_le_one_right ih.1 (by linarith)).trans ih.2⟩

/-- An exit at a given stage costs its full conditional mass, weighted by arrival. -/
theorem stop_bounds (U : Preparation N) (F : Fin N → Bool) (i : ℕ) :
    0 ≤ stop U F i ∧ stop U F i ≤ reach U F i ∧ stop U F i ≤ fire U F i := by
  have h := fire_bounds U F i
  have g := reach_bounds U F i
  exact ⟨mul_nonneg g.1 h.1, mul_le_of_le_one_right g.1 h.2, mul_le_of_le_one_left h.1 g.2⟩

end Qatlib.Papers.QCounting98.MainResults.CountRel
