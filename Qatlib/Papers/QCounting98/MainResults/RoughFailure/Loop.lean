/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.RoughFailure.Precision
public import Qatlib.Papers.QCounting98.MainResults.CountRel.History

@[expose] public section

/-!
# A legal three-stage prefix beyond the claimed logarithmic stopping count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.RoughFailure

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.QCounting98.MainResults.CountRel

/-- The first three pilots have true frequencies below the early threshold. -/
theorem small_phase : phase 16 1 ≤ 1 / 12 := by
  have hs : (1/4 : ℝ) ≤ Real.sin (pi / 12) := by
    have hx : pi / 12 ≤ 27 / 100 := by linarith [Real.pi_lt_d2]
    have hp : 0 ≤ pi / 12 := by positivity
    have h := pow_le_pow_left₀ hp hx 3
    linarith [Real.pi_gt_d2, sine_cubic hp]
  have he : sqrt ((1 : ℝ) / 16) = 1 / 4 := by norm_num
  have hh := (Real.arcsin_le_iff_le_sin
    (show (1 / 4 : ℝ) ∈ Set.Icc (-1) 1 from ⟨by norm_num, by norm_num⟩)
    (show pi / 12 ∈ Set.Icc (-(pi / 2)) (pi / 2) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).mpr hs
  unfold phase
  norm_num only [Nat.cast_one, Nat.cast_ofNat, he]
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)

private theorem together {X : Type} [Fintype X] (p : FinDist X)
    (E G : X → Prop) (h : chance p E < chance p G) :
    ∃ x, 0 < p.prob x ∧ ¬ E x ∧ G x := by
  by_contra! hb
  have hh : chance p G ≤ chance p E := by
    unfold chance
    rw [sum_filter, sum_filter]
    apply sum_le_sum
    intro x _
    by_cases hg : G x
    · rw [ite_eq_left hg]
      by_cases he : E x
      · exact le_of_eq (ite_eq_left he).symm
      rw [ite_eq_right he]
      exact le_of_not_gt (fun hp => hb x hp he hg)
    rw [ite_eq_right hg]
    split
    · exact p.nonneg x
    exact le_rfl
  exact h.not_ge hh

/-- A stage of this prefix has a positive-mass record that is accurate within one bin
and yet continues. This holds for the actual amplified median budget. -/
theorem accurate_continue (i : ℕ) (hi : i < 3) :
    ∃ ω, 0 < (pilots (N := 16) (walsh 4) singletonInput i).prob ω ∧
      |reading (pairs 16) ω - (grid i : ℝ) * phase 16 1| < 1 ∧ ¬ fires (pairs 16) ω := by
  have hl : (grid i : ℝ) ≤ 16 := by
    exact_mod_cast (show grid i ≤ 16 from grid_mono.monotone (show i ≤ 2 by omega))
  have ht : 2 * (sourceMarked singletonInput).card ≤ 16 := by rw [singleton_weight]; decide
  have hx : (grid i : ℝ) * phase 16 (sourceMarked singletonInput).card ≤ 147 / 100 := by
    rw [singleton_weight]
    have hp := (phase_range (N := 16) (t := 1) (by decide) (by decide)).1
    linarith [mul_le_mul hl small_phase hp (by norm_num)]
  have he := early_rate (P := grid i) (N := 16) (walsh (i+2)) (walsh 4)
    singletonInput (pairs 16) (grid_valid i) ht hx
  have hf := frequency_failure (P := grid i) (N := 16) (walsh (i+2)) (walsh 4)
    singletonInput (pairs 16) ht (grid_valid i)
  rw [singleton_weight] at hf
  have hb : (9999 / 10000 : ℝ) ^ pairs 16 ≤ 1 / 2 := by
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by unfold pairs; omega : 10000 ≤ pairs 16)) half_block
  have hd := stay_rate (P := grid i) (N := 16) (walsh (i+2)) (walsh 4)
    singletonInput (pairs 16)
  have hh := together _ (fun ω => ¬ |reading (pairs 16) ω -
    (grid i : ℝ) * phase 16 1| < 1) (fun ω => ¬ fires (pairs 16) ω)
    (lt_of_le_of_lt hf (by rw [hd]; linarith only [late_decay 16, he, hb]))
  obtain ⟨ω, hω, hgood, hpass⟩ := hh
  exact ⟨ω, hω, not_not.mp hgood, hpass⟩

/-- For `N=16` and `t=1`, the displayed base-two logarithm is three. A real positive-mass
history can continue after all three accurate pilot medians. This contradicts a literal
iteration count, without affecting the order of growth in Corollary 3. -/
theorem past_three :
    2 * sqrt ((16 : ℝ) / 1) = 8 ∧ Nat.log 2 8 = 3 ∧
      ∃ ω : History 16 3, 0 < (historyLaw (N := 16) (walsh 4) singletonInput 3).prob ω ∧
        continued ω ∧ ∀ i, |reading (pairs 16) (ω i) -
          (grid i.val : ℝ) * phase 16 1| < 1 := by
  have h (i : Fin 3) := accurate_continue i.val i.isLt
  choose w hw ha hf using h
  exact ⟨by norm_num, by decide, w, prod_pos (s := univ) (fun i _ => hw i), hf, ha⟩

end Qatlib.Papers.QCounting98.MainResults.RoughFailure
