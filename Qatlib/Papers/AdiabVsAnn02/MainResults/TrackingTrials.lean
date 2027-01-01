/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingAverages
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three trial vectors and separation of endpoint costs

The normalized coherent states at site probabilities 1/2, 7/10
and 3/50 bound the common ground energy. Combined with the layer
inequalities, this forces two near-minimizers on opposite sides
of the cut to have separated final-cost expectations.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Real Coherent Tunneling
variable {n : ℕ} {s E : ℝ} {v : Fin (n+1) → ℝ}

/-- The upper envelope of the ground energy is bounded by each
of these three trial lines. -/
def TrialBounds (s E : ℝ) : Prop :=
  E ≤ s*(13/6) ∧ E ≤ (1-s)*(17/100)+s*(181/100) ∧ E ≤ (1-s)*(53/50)+s*(33/50)

/-- Multiplying by the common positive factor preserves the
variational comparison against every normalized state. -/
theorem energy_min (hv : Ground (symH 3 n s) v) {x : Fin (n+1) → ℝ}
    (hx : ∑ i, (x i)^2 = 1) : energy v s ≤ energy x s :=
  mul_le_mul_of_nonneg_left (hv.2 x hx) (by unfold scale; positivity)

private theorem trial_line (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hv : Ground (symH 3 n s) v) (c a b : ℝ) (hc : c ∈ Set.Icc (-1:ℝ) 1)
    (ha : 2*(1-√(1-c^2)) ≤ a) (hb : gSym 3 (1/2*(1-c)) ≤ b) :
    energy v s ≤ (1-s)*a+s*b := by
  have hp : 0 < n := by omega
  have h := energy_min hv (normalized n (arccos c))
  have he : scale n = (2/(n:ℝ))^3 := by rw [scale,div_pow]; norm_num
  have ht : 0 ≤ effectivePotential 3 (arccos c) s :=
    effectivePotential_nonneg _ _ _ (by norm_num) hs.1 hs.2
      (sin_le_one _) (neg_one_le_cos _) (cos_le_one _)
  unfold energy at h ⊢
  rw [he,scaled_mean _ hp] at h
  have hh := h.trans (mul_le_of_le_one_left ht (factor_bounds hn).2)
  rw [effectivePotential,sin_arccos,cos_arccos hc.1 hc.2] at hh
  push_cast at hh
  rw [he]
  linarith only [hh,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hb hs.1]

/-- Three explicit coherent trial states control the exact ground energy. -/
theorem trials (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hv : Ground (symH 3 n s) v) : TrialBounds s (energy v s) := by
  refine ⟨?_,?_,?_⟩
  · simpa using trial_line hn hs hv 0 0 (13/6) (by constructor <;> norm_num)
      (by norm_num) (by norm_num [gSym])
  · apply trial_line hn hs hv (-2/5) _ _ (by constructor <;> norm_num)
    · have hh : 183/200 ≤ √(1-(-2/5:ℝ)^2) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    · norm_num [gSym]
  · apply trial_line hn hs hv (22/25) _ _ (by constructor <;> norm_num)
    · have hh : 47/100 ≤ √(1-(22/25:ℝ)^2) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    · norm_num [gSym]

private theorem left_algebra {K P : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (he : TrialBounds s E)
    (hk : 3/1000 ≤ K) (hj : 93/50 ≤ 13/10*K+17/20*P) (hp : 0 ≤ P)
    (hl : (1-s)*K+s*P ≤ E+1/1000) : 1/2000 ≤ s ∧ P ≤ 5/4 := by
  constructor
  · linarith only [he.1,hl,mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hs.2),
      mul_nonneg hs.1 hp]
  by_contra! hb
  rcases le_total s (17/43) with h|h
  · have hc : 0 ≤ 17-43*s := by linarith
    linarith only [h,hs.1,hl,he.1,mul_le_mul_of_nonneg_left hk hc,
      mul_le_mul_of_nonneg_left hj hs.1]
  have hc : 0 ≤ 43*s-17 := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hs.2)
  have h₂ := mul_le_mul_of_nonneg_left hb.le hc
  rcases le_total s (10/23) with h'|h'
  · linarith only [h,h',hl,he.2.1,h₁,h₂]
  · linarith only [hs.2,h',hl,he.2.2,h₁,h₂]

/-- A left-supported state within 1/1000 of the scaled ground energy
has low final cost, and its parameter stays away from zero. -/
theorem low_left (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : TrialBounds s E) (hv : ∑ i, (v i)^2 = 1)
    (hl : ∀ i, cut n < i.val → v i = 0) (ha : energy v s ≤ E+1/1000) :
    1/2000 ≤ s ∧ problem v ≤ 5/4 := by
  obtain ⟨hk,hj,hp⟩ := left_average hn hv hl
  rw [affine] at ha
  exact left_algebra hs he hk hj hp ha

/-- A right-supported state within 1/1000 of the scaled ground energy
has high final cost, and its parameter stays away from one. -/
theorem high_right (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : TrialBounds s E) (hv : ∑ i, (v i)^2 = 1)
    (hr : ∀ i, i.val ≤ cut n → v i = 0) (ha : energy v s ≤ E+1/1000) :
    s ≤ 9/10 ∧ 33/25 ≤ problem v := by
  obtain ⟨hk,hp⟩ := right_average hn hv hr
  rw [affine] at ha
  exact ⟨by linarith only [ha,he.2.2,mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hp hs.1],hp⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
