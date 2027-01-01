/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Pair.Rate
public import Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials

@[expose] public section

/-!
# Randomized integer circuits attaining the unknown-phase guarantee
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Pair

open Word Modes Profile
open Real (pi sqrt sin cos)
open Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
open Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements

variable {d : ℝ}
open Qatlib.Papers.GroverArbAmp98.MainResults.EnsembleTrials

/-- A bounded sinusoidal marginal at the source frequency, with the
profile determined by the state. -/
def signal (d A D φ : ℝ) (p : ℕ → ℝ) : Prop :=
  0 ≤ D ∧ D ≤ A ∧ A+D ≤ 1 ∧
    ∀ n : ℕ, p n = A-D*cos (2*(d*n+φ))

variable {A D φ : ℝ} {p : ℕ → ℝ}

/-- All integer samples are probabilities and are bounded by their real envelope. -/
theorem interval (h : signal d A D φ p) (t : ℕ) :
    p t ∈ Set.Icc (0:ℝ) 1 ∧ p t ≤ A+D := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rw [h₄ t]
  have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (2*(d*t+φ))) h₁
  have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*(d*t+φ))) h₁
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

/-- The mixed circuit is selected using only the two adjacent gaps. -/
theorem mixed (hd : 0 < d) (hu : d < pi) (h : signal d A D φ p) (t : ℕ) :
    second d p t ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := rate_range hd hu
  obtain ⟨hl,hr⟩ := chance_mem ha hb
  obtain ⟨hl₁,hr₁⟩ := (interval h (t+lower (rate d))).1
  obtain ⟨hl₂,hr₂⟩ := (interval h (t+(lower (rate d)+1))).1
  unfold second mix
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hr) hl₁) (mul_nonneg hl hl₂),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hr) hr₁,
      mul_le_of_le_one_right hl hr₂]⟩

/-- The original exact half-period rule and its two-point interpolation
give the same baseline lower bound, uniformly in the unknown phase. -/
theorem identity (hd : 0 < d) (hu : d < pi) (h : signal d A D φ p) (t : ℕ) :
    let q := firstChance (rate d)
    q * p t + (1-q) * second d p t = A := by
  obtain ⟨ha,hb⟩ := rate_range hd hu
  have hh := choose_baseline ha hb A D (start d φ t)
  have he : (fun k : ℕ => successAt A D (start d φ t + rate d * k)) =
      (fun k => p (t+k)) := by
    funext k
    rw [successAt,orient,h.2.2.2]
  rw [he] at hh
  exact hh

/-- Two fresh measured runs attain at least half the real envelope.
A fixed time is tested first. The randomized second time is independent of
the initial amplitudes and uses no information from the first observation. -/
theorem hit (hd : 0 < d) (hu : d < pi) (h : signal d A D φ p) (t : ℕ) :
    let q := pairSuccess (p t) (second d p t)
    (A+D)/2 ≤ q ∧ q ≤ 1 ∧ 1-q = (1-p t)*(1-second d p t) := by
  obtain ⟨ha,hb⟩ := rate_range hd hu
  obtain ⟨hl,hr⟩ := first_mem ha hb
  obtain ⟨he,hq,hm⟩ := product_law (interval h t).1 (mixed hd hu h t)
  have hx := identity hd hu h t
  dsimp only at hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
  exact ⟨by linarith only [h.2.1,hx,mul_le_mul_of_nonneg_left h₁ hl,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr)],hq,hm⟩

end Qatlib.Papers.RecurGrover00.MainResults.Pair
