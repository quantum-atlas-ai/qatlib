/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.SortedMedianGeneralDelta
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Averages

@[expose] public section

/-!
# A Bernoulli majority bound for actual records with any fixed bias
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Repetition

open Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Law of `2r+1` fresh trials. Each record has the product of the individual Born masses. -/
def batch (p : FinDist X) (r : ℕ) : FinDist (Fin (2 * r + 1) → X) :=
  independentSampleLaw (fun _ => p)

/-- Any event requiring a majority of individually bad trials has exponentially small
mass. No common wrong answer is required on the bad trials. -/
theorem majority (p : FinDist X) (r : ℕ) (B : X → Prop)
    (E : (Fin (2 * r + 1) → X) → Prop) (δ : ℝ)
    (hδ : δ < 1 / 2) (hb : chance p B ≤ δ)
    (he : ∀ ω, E ω → r + 1 ≤ (univ.filter (fun i => B (ω i))).card) :
    chance (batch p r) E ≤ (4 * δ * (1 - δ)) ^ r := by
  let b := chance p B
  have hn : 0 ≤ b := positive_chance p B
  have hu : b ≤ 1 - b := by dsimp [b]; linarith
  have hsum : (∑ x ∈ univ.filter (fun x => ¬ B x), p.prob x) = 1 - b := by
    convert! exclude p B using 1
    unfold chance
    congr 2
  have hh := probEvent_bad_majority_le (L := 2 * r + 1) p B (r + 1)
  rw [hsum] at hh
  have hbound := hh.trans (bad_subsets_sum_le r hn hu)
  have hs := subevent (batch p r) (E := E)
    (F := fun ω => r + 1 ≤ (univ.filter (fun i => B (ω i))).card) he
  have hm : chance (batch p r) (fun ω => r + 1 ≤ (univ.filter (fun i => B (ω i))).card) =
      p.probEvent (L := 2 * r + 1) (fun ω => r + 1 ≤ (univ.filter (fun i => B (ω i))).card) := by
    unfold FinDist.probEvent chance
    congr 2
  rw [hm] at hs
  refine (hs.trans hbound).trans ?_
  change 1 / 2 * (2 * Real.sqrt (b * (1 - b))) ^ (2 * r + 1) ≤ _
  have h₀ : 0 ≤ b * (1 - b) := mul_nonneg hn (hn.trans hu)
  have h₁ : 2 * Real.sqrt (b * (1 - b)) ≤ 1 := by
    have h : Real.sqrt (b * (1 - b)) ≤ 1 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (b - 1 / 2)]⟩
    linarith
  have h₂ : (2 * Real.sqrt (b * (1 - b))) ^ 2 ≤ 4 * δ * (1 - δ) := by
    rw [mul_pow, Real.sq_sqrt h₀]
    have ht : b ≤ δ := hb
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1 - δ - b by linarith)]
  rw [pow_succ, pow_mul]
  exact (by
    have h := pow_le_pow_left₀ (by positivity) h₂ r
    have hf := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ ((2 * Real.sqrt (b * (1 - b))) ^ 2) ^ r by positivity)
    linarith only [h, hf, show 0 ≤ ((2 * Real.sqrt (b * (1 - b))) ^ 2) ^ r by positivity])

end Qatlib.Papers.QCounting98.MainResults.Repetition
