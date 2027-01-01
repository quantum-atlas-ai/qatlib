/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.RoundBounds
public import Qatlib.Papers.BndErrSearch03.MainResults.BoundedErrorSearchAmplification

@[expose] public section

/-!
# Accumulated loss before a successful measurement

We use the squared amplification identity from [HoyerMoscaDeWolf2003,
pp. 5–7] directly. Telescoping a lower bound on probabilities avoids
division by a possibly zero initial amplitude and remains valid when
the signed gain is negative.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

open BoundedErrorSearchAmplification

/-- An additive upper bound on the loss in the normalized squared amplitude
at a single improvement, with normalization postponed until the end. -/
def loss (V : Verifier X I W) (x : X) (f : I → Bool) (i₀ : I) (k : ℕ) : ℝ :=
  8 / 3 * (good V x f i₀ k + bad V x f i₀ k) + tolerance (k+6)

private theorem squared_gain {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e ∧ e ≤ 1) :
    9 * (1 - (8 / 3 * p + e)) ≤ (3 - 4 * p) ^ 2 * (1 - e) := by
  linarith [mul_nonneg hp he.1, mul_nonneg (sq_nonneg p) (sub_nonneg.mpr he.2)]

variable (h : V.Reliable x f) (i₀ : I)

include h

/-- The ideal gain of nine is reduced by at most the ideal upper envelope
times the loss in this round. -/
theorem growth_step (k : ℕ) :
    9 * (good V x f i₀ k - 9 ^ k * fraction f * loss V x f i₀ k) ≤
      good V x f i₀ (k+1) := by
  have hg : 0 ≤ good V x f i₀ k := by
    unfold good Experiment.flagged
    apply Experiment.nonneg
  have hb : 0 ≤ bad V x f i₀ k := by
    unfold bad Experiment.flagged
    apply Experiment.nonneg
  have he := tolerance_bounds (k+6)
  have hl : 0 ≤ loss V x f i₀ k :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg hg hb)) he.1
  refine le_trans ?_ (lower_step h i₀ k)
  have hu := mul_le_mul_of_nonneg_right (upper_bounds h i₀ k).1 hl
  have hl' := mul_le_mul_of_nonneg_right (squared_gain (add_nonneg hg hb) he) hg
  unfold loss at *
  linarith

/-- A cumulative lower bound on marked, positively flagged mass for
the actual recursively composed checker circuits. -/
theorem growth (m : ℕ) :
    9 ^ m * fraction f * (9 / 10 - ∑ k ∈ range m, loss V x f i₀ k) ≤
      good V x f i₀ m := by
  induction m with
  | zero => simpa [mul_comm] using (initial_bounds h i₀).1
  | succ k ih =>
    refine le_trans ?_ (growth_step h i₀ k)
    rw [sum_range_succ, pow_succ]
    linarith

/-- The contribution from past marked weights is at most one eighth
of the current ideal envelope. The other two errors are summable. -/
theorem loss_sum (m : ℕ) (hm : 9 ^ m * fraction f ≤ 1 / 9) :
    ∑ k ∈ range m, loss V x f i₀ k ≤ 19 / 50 := by
  have hf : 0 ≤ fraction f := by unfold fraction; positivity
  have h₁ : ∑ k ∈ range m, good V x f i₀ k ≤ 1 / 72 := by
    refine (sum_le_sum fun k _ => (upper_bounds h i₀ k).1).trans ?_
    rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_right (geom_sum_nine_le m) hf]
  have h₂ : ∑ k ∈ range m, bad V x f i₀ k ≤ 1 / 10 * (64 / 55) := by
    refine (sum_le_sum fun k _ => (upper_bounds h i₀ k).2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_sixtyfour_le m) (by norm_num)
  have h₃ : ∑ k ∈ range m, tolerance (k+6) ≤ 1 / 32 := by
    simp only [tolerance, pow_add, ← sum_mul]
    linarith [sum_half_le_two m]
  simp only [loss, sum_add_distrib, ← mul_sum]
  linarith

/-- At a suitable scale the probability of measuring a marked address,
even with a positive flag required, is at least one in 160. -/
theorem marked_at_scale {m : ℕ} (hl : 1 / 81 ≤ 9 ^ m * fraction f)
    (hu : m = 0 ∨ 9 ^ m * fraction f ≤ 1 / 9) :
    1 / 160 ≤ good V x f i₀ m := by
  have hs : ∑ k ∈ range m, loss V x f i₀ k ≤ 19 / 50 := by
    rcases hu with rfl | h'
    · norm_num
    exact loss_sum h i₀ m h'
  refine le_trans ?_ (growth h i₀ m)
  nlinarith

end Qatlib.Papers.BndErrSearch03.MainResults.Search
