/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive mean response for sufficiently large independent sums

The correlation of the tested and original scores enters only through
the sum of coordinate cross moments. Each summand may have a
different, asymmetric law. Either fixed tie convention is valid.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable (p : Fin m → FinDist P) (u z : Fin m → P → ℝ) (S : Finset (Fin m))
variable (hu : ∀ i, (p i).expect (u i) = 0) (hz : ∀ i, (p i).expect (z i) = 0)
variable (ha : ∀ i t, |u i t| ≤ 1) (hb : ∀ i t, |z i t| ≤ 1)
variable {H δ : ℝ} (hs : (S.card:ℝ) ≤ H^2)
variable (hp : 0 < δ) (hδ : δ ≤ 1) (hH : cutoff δ ≤ H)
variable (h₁ : δ*H^2 ≤ pairing p u z S) (h₂ : δ*H^2 ≤ pairing p z z S)

/-- The interval chosen by the smoothing scale captures little mass. -/
theorem rare (hz : ∀ i, (p i).expect (z i) = 0) (hb : ∀ i t, |z i t| ≤ 1)
    (hs : (S.card:ℝ) ≤ H^2) (hp : 0 < δ) (hδ : δ ≤ 1) (hH : cutoff δ ≤ H)
    (h₂ : δ*H^2 ≤ pairing p z z S) :
    test p z S (band (width δ*H)) ≤ margin δ ^ 2 := by
  have h := (cutoff_pos hp).trans_le hH
  have he := (ready hp hδ hH).1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < δ*H^2)
  refine (mul_le_mul_of_nonneg_right h₂ (band_mass _ _ _ _)).trans
    ((band_bound p z S hz hb h hs (by linarith : 0 ≤ width δ*H)).trans ?_)
  have eq : δ * H^2 * margin δ^2 = 4*(width δ*H)*H := by rw [width];ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right he h.le,h]

include hu hz ha hb hs hp hδ h₁

/-- Both smoothed correlations use the same derivative expectation. -/
theorem compare {T : ℝ} (hT : 0 ≤ T) :
    δ*(T^2 * (test p z S abs - T)) ≤ score p u z S (ramp T) + 8*H^2 := by
  have he := (abs_le.mp (expansion p z z S hz hb hb hT)).2
  have hf := (abs_le.mp (expansion p u z S hu ha hb hT)).1
  have hv : δ*pairing p z z S ≤ pairing p u z S :=
    (mul_le_mul_of_nonneg_left ((pairing_upper p z z S hb hb).trans hs) hp.le).trans h₁
  have hx := mul_le_mul_of_nonneg_right hv (slope_mean p z S T)
  have hn := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) S.card)
  refine (mul_le_mul_of_nonneg_left (self_test p z S hT) hp.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he hp.le,hf,hx,hn,hs]

include hH h₂

/-- Sufficient cross and second moments give a positive correlation
at the original discontinuous sign test. -/
theorem positive (b : Bool) : margin δ*H ≤ score p u z S (sign b) := by
  have h := (cutoff_pos hp).trans_le hH
  have ht := mul_pos (width_pos hp) h
  have h₃ := abs_lower p z S hs hz hb h hp.le h₂
  have h₄ := compare p u z S hu hz ha hb hs hp hδ h₁ ht.le
  have h₅ := sign_cost p u z S hu ha h hs (margin_pos hp) ht.le
    (rare p z S hz hb hs hp hδ hH h₂) b
  have h₆ := (ready hp hδ hH).2
  have h₇ := (budget hp hδ h).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub h₃ (le_refl (width δ*H))) hp.le)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [h₄,h₅,h₆,mul_le_mul_of_nonneg_left h₇ (sq_nonneg (width δ*H))]

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
