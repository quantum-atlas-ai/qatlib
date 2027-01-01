/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Sandwich
public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Sign and range checks for (7) and (50)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Real (pi)
open Incidence

/-- Turning off the cost layer gives mean centered cost zero, with or
without the mixer. In particular this includes the baseline below (7). -/
theorem zero (A : E3Instance n) (β : ℝ) : qaoaExp A 0 β = 0 := by
  have he := Readout.physical A 0
  simp [Readout.signal] at he
  refine Eq.trans ?_ he
  simp only [qaoaExp,Physical.uniform]

/-- At negative phase in the fourth quadrant, both inequalities reverse. -/
theorem reversed {T : Finset (Triple n)} {D : ℕ} {γ : ℝ} (hb : bounded T D)
    (hs : Real.sin γ ≤ 0) (hc : 0 ≤ Real.cos γ) :
    T.card / (2:ℝ) * Real.sin γ ≤ meanExp T (-γ) (pi/4) ∧
      meanExp T (-γ) (pi/4) ≤ T.card / (2:ℝ) * Real.sin γ * Real.cos γ ^ (3*D) := by
  obtain ⟨h₁,h₂⟩ := equation50 hb (γ := -γ) (by simpa using hs) (by simpa using hc)
  simp only [neg_neg,Real.sin_neg,Real.cos_neg,mean_odd T γ] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

/-- One equation at γ = −π/2 refutes the lower bound of (50) interpreted
without a sign restriction. It satisfies the occurrence cap D = 1. -/
theorem negative (p : Triple n) :
    bounded {p} 1 ∧ meanExp {p} (-(-(pi/2))) (pi/4) <
      ({p} : Finset (Triple n)).card / (2:ℝ) * Real.sin (-(pi/2)) *
        Real.cos (-(pi/2)) ^ (3*(1:ℕ)) := by
  constructor
  · intro i
    exact (Finset.card_filter_le _ _).trans (by simp)
  · rw [exact_mean]
    have h : near {p} p = ∅ := by simp [near,p.sites_card]
    norm_num [h]

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
