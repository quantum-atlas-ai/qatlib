/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.TrialPolynomial
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict sign of the left-well comparison energy
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- Uniform negativity on the rational box certified at the left well. -/
theorem test_negative (hs : Window s) (hp : p ∈ Set.Ioo (59/1000:ℝ) (6/100)) :
    testLimit s p < 0 := by
  have h₀ : 55/1000 ≤ p*(1-p) := by
    have h := mul_le_mul hp.1.le (sub_le_sub_left hp.2.le 1)
      (by norm_num : (0:ℝ) ≤ 1-6/100) (by linarith only [hp.1])
    linarith only [h]
  have h₁ : p*(1-p) ≤ 57/1000 := by
    have h := mul_le_mul hp.2.le (sub_le_sub_left hp.1.le 1)
      (by linarith only [hp.2]) (by norm_num)
    linarith only [h]
  have hz : 0 ≤ p*(1-p) := le_trans (by norm_num) h₀
  have hr : spread p ≤ 24/100 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h₁]⟩
  have h₂ : 79/10 ≤ s*(-curvature p) := by
    have ht : 183/10 ≤ -curvature p := by unfold curvature; linarith only [hp.2]
    linarith only [mul_le_mul hs.1.le ht (by norm_num) (by linarith only [hs.1])]
  have hu := mul_le_mul h₂
    (show 4*(55/1000:ℝ)^2+12*(55/1000:ℝ)^3 ≤ 4*(p*(1-p))^2+12*(p*(1-p))^3 by
      gcongr)
    (by norm_num) (by linarith only [h₂])
  have hv := mul_le_mul (show 8*(1-s) ≤ 46/10 by linarith only [hs.1])
    hr (show 0 ≤ spread p from sqrt_nonneg _) (by norm_num)
  have hw := mul_le_mul hv h₁ hz (by norm_num)
  have hh := pow_le_pow_left₀ hz h₁ 2
  unfold testLimit
  linarith only [hu,hw,hh,h₁]

/-- The finite trial is eventually strictly below the shifted target. -/
theorem finite_sign (h : Wells 3 s θ φ) :
    ∀ᶠ n : ℕ in atTop, testValue s (weight θ) (1/n) < 0 := by
  have ht := ((test_continuous s (weight θ)).tendsto 0).comp inv_size
  rw [test_zero s (locations h).1] at ht
  exact ht.eventually (gt_mem_nhds (test_negative (rounded h.crossing) (well_bounds h).1))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
