/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.RightExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive quadratic term and a separated finite correction in the right well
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

private theorem right_region (hp : p ∈ Set.Ioo (7/10:ℝ) (701/1000)) :
    p ∈ Set.Ioo (0:ℝ) 1 ∧ 209/1000 ≤ p*(1-p) ∧ p*(1-p) ≤ 211/1000 ∧
    spread p ≤ 46/100 ∧ 37/100 ≤ -curvature p ∧ -curvature p ≤ 4/10 := by
  have h₀ := hp.1
  have h₁ := hp.2
  have hu : p ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith only [h₀],by linarith only [h₁]⟩
  have hl : 209/1000 ≤ p*(1-p) := by
    linarith only [mul_le_mul h₀.le (sub_le_sub_left h₁.le 1) (by norm_num) hu.1.le]
  have hr : p*(1-p) ≤ 211/1000 := by
    linarith only [mul_le_mul h₁.le (sub_le_sub_left h₀.le 1)
      (sub_pos.mpr hu.2).le (by norm_num)]
  exact ⟨hu,hl,hr,sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hr]⟩,
    by unfold curvature;linarith only [h₁],by unfold curvature;linarith only [h₀]⟩

/-- The ratio adjustment still leaves positive spatial curvature at the second well. -/
theorem principal_positive (hs : Window s) (hp : p ∈ Set.Ioo (7/10:ℝ) (701/1000)) :
    0 < principal s p p := by
  obtain ⟨hi,_,hu,hr,h₁,h₂⟩ := right_region hp
  have he := mul_le_mul hr (show s ≤ 435/1000 by linarith only [hs.2])
    (show 0 ≤ s by linarith only [hs.1]) (by norm_num)
  have hh := mul_le_mul he h₂ (show 0 ≤ -curvature p by linarith only [h₁]) (by norm_num)
  have hg := mul_le_mul (show 565/1000 ≤ 1-s by linarith only [hs.2])
    (show 97/100 ≤ 1-p*(1-p)/10 by linarith only [hu])
    (by norm_num) (by linarith only [hs.2])
  apply pos_of_mul_pos_right _ (spread_pos hi).le
  rw [principal_center hi]
  linarith only [hh,hg]

/-- The adjusted right-well finite shift is better than −0.025/n. -/
theorem remainder_lower (hs : Window s) (hp : p ∈ Set.Ioo (7/10:ℝ) (701/1000)) :
    -1/40 < remainder s p p 0 := by
  obtain ⟨hi,hl,_,hr,h₁,_⟩ := right_region hp
  have he := mul_le_mul (show 434/1000 ≤ s by linarith only [hs.1]) h₁
    (by norm_num) (by linarith only [hs.1])
  have hh := mul_le_mul he hl (by norm_num) (by linarith only [he])
  have hg := mul_le_mul (show 1-s ≤ 566/1000 by linarith only [hs.1]) hr
    (spread_pos hi).le (by norm_num)
  rw [remainder_center hi]
  linarith only [hh,hg]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
