/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sharper probability for the zero prefix of the dyadic loop
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {N M k : ℕ}

/-- The zero label alone already supplies this lower bound. -/
theorem zero_observation (hN : 0 < N) (S : Finset (Fin N))
    (l : Fin (basicApproxCountLoopCap N)) :
    (basicApproxCountLoopLaw hN S l).prob ⟨0,by positivity⟩ ≤ loopZeroMass hN S l ∧
    loopZeroMass hN S l ≤ 1 := by
  let p := basicApproxCountLoopLaw hN S l
  let E := fun z : Fin (2 * 2^l.val) => estimate N z = 0
  have he : loopZeroMass hN S l = chance p E := by
    rw [chance, sum_filter]
    rfl
  rw [he]
  constructor
  · apply single_le_sum (f:=p.prob) (fun z _ => p.nonneg z)
    exact mem_filter.mpr ⟨mem_univ _,estimate_zero N rfl⟩
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => p.nonneg i)).trans_eq p.sum_one

/-- The sum of the individual deficit bounds is at most the square
of the last scale. -/
theorem sum_loss (θ : ℝ) (L n : ℕ) (hn : n ≤ L) :
    (∑ l : Fin L, if l.val < n then ((2 * 2 ^ l.val : ℝ) * θ)^2/2 else 0) ≤
      ((2:ℝ)^n * θ)^2 := by
  let f := fun j : ℕ => ((2 * 2 ^ j : ℝ) * θ)^2/2
  have he : (range L).filter (fun j => j < n) = range n := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    omega
  change (∑ i : Fin L, (fun j => if j < n then f j else 0) i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < n then f j else 0), ← sum_filter, he]
  clear he hn
  induction n with
  | zero => simpa only [range_zero, sum_empty] using
      (sq_nonneg ((2:ℝ)^0 * θ))
  | succ n ih =>
    rw [sum_range_succ]
    apply le_trans (add_le_add_left ih _)
    dsimp only [f]
    rw [pow_succ (2:ℝ) n]
    nlinarith only [sq_nonneg ((2:ℝ)^n * θ)]

theorem lower_prefix (hN : 0 < N) (S : Finset (Fin N))
    {θ : ℝ} (hθ : 0 < θ) (ha : (S.card:ℝ)/N = Real.sin θ ^ 2)
    {n : ℕ} (hn : n ≤ basicApproxCountLoopCap N)
    (hs : (2:ℝ)^n * θ ≤ 1/5) :
    24/25 ≤ chance (doubling hN S) (prefixZero N n) := by
  have hπ : θ < pi/2 := by
    have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)) hθ.le
    linarith only [hs,hl,Real.pi_gt_three]
  let p := fun l : Fin (basicApproxCountLoopCap N) =>
    if l.val < n then loopZeroMass hN S l else 1
  have hb (l) : 0 ≤ p l ∧ p l ≤ 1 := by
    unfold p
    split
    · have h := zero_observation hN S l
      exact ⟨((basicApproxCountLoopLaw hN S l).nonneg _).trans h.1,h.2⟩
    exact ⟨zero_le_one,le_rfl⟩
  have he (l : Fin (basicApproxCountLoopCap N)) :
      1 - p l ≤ if l.val < n then ((2 * 2 ^ l.val:ℝ) * θ)^2/2 else 0 := by
    by_cases hl : l.val < n
    · have ht : (2 * 2 ^ l.val:ℝ) * θ ≤ 1/5 := by
        rw [← pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hl) hθ.le) hs
      have hz := basicApproxCount_loop_zero_lower hN S θ hθ hπ ha l ht
      simp only [p, ite_eq_left hl]
      linarith only [hz,(zero_observation hN S l).1]
    · simp [p,hl]
  have h₁ := basicApproxCount_product_defect univ p (fun i _ => (hb i).1) (fun i _ => (hb i).2)
  have h₂ := (sum_le_sum (fun i _ => he i)).trans (sum_loss θ _ _ hn)
  have h₃ := pow_le_pow_left₀ (by positivity) hs 2
  rw [chance, sum_filter]
  change 24/25 ≤ ∑ ω, if prefixZero N n ω then basicApproxCountPrefixWeight hN S ω else 0
  rw [basicApproxCount_prefix_zero_factor]
  change 24/25 ≤ ∏ i, p i
  linarith only [h₁,h₂,h₃]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
