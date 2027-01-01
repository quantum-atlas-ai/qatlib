/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Joint.Tails
public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Limit
public import Qatlib.Papers.QAOABddOcc14.MainResults.Latin.Counterexample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A valid typical-case guarantee at finite degree and in the double limit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Joint

variable {n : ℕ}

open Real (pi)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Incidence

variable (T : Finset (Triple n)) (γ : ℝ)

open Filter Topology

variable {D : ℕ}

/-- Equation (50) for the uncentered joint observable. -/
theorem profile_bound (hb : bounded T D)
    (hs : 0 ≤ Real.sin γ) (hc : 0 ≤ Real.cos γ) :
    T.card * Latin.profile D γ ≤ (law T γ).expect (score T) := by
  rw [mean,Latin.profile]
  linarith only [(Signs.equation50 hb hs hc).1]

/-- Subtracting a positive margin from the correct finite-degree
expression gives an explicit confidence bound for the output string. -/
theorem typical (hb : bounded T D)
    (hs : 0 ≤ Real.sin γ) (hc : 0 ≤ Real.cos γ) (hm : 0 < T.card)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - (spread D / δ^2) / T.card ≤ success T γ (T.card * (Latin.profile D γ - δ)) := by
  have hp : (0:ℝ) < T.card := by exact_mod_cast hm
  rw [show (spread D / δ^2) / T.card = T.card * spread D / (T.card * δ)^2 by field_simp]
  apply lower _ _ hb (mul_pos hp hδ)
  rw [mul_sub]
  exact sub_le_sub (profile_bound T γ hb hs hc) le_rfl

/-- The phase in (51) at the optimizer of (52). -/
def angle (D : ℕ) := (1 / Real.sqrt 3) / Real.sqrt D

/-- The chosen angle eventually belongs to the range of (50). -/
theorem angle_range :
    ∀ᶠ D in atTop, 0 ≤ Real.sin (angle D) ∧ 0 ≤ Real.cos (angle D) := by
  have h : Tendsto angle atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (gt_mem_nhds (half_pos Real.pi_pos))] with D hd
  have hn : 0 ≤ angle D := by unfold angle;positivity
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hn (hd.le.trans (half_le_self Real.pi_pos.le)),
    Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hn,hd.le⟩⟩

/-- For every strictly smaller asymptotic coefficient, choose sufficiently
large D first. The displayed failure bound then decays as 1/m for fixed D.
This assertion concerns the measured string and its distribution. -/
theorem corrected {c : ℝ} (hc : c < 1 / (2 * Real.sqrt (3 * Real.exp 1))) :
    ∀ᶠ D in atTop, ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} (T : Finset (Triple n)), bounded T D → 0 < T.card →
        1 - K / T.card ≤ success T (angle D) (T.card * (1/2 + c / Real.sqrt D)) := by
  have he : 2*c < 1 / Real.sqrt (3*Real.exp 1) := by
    rw [show 1 / (2 * Real.sqrt (3*Real.exp 1)) =
      (1/2) * (1 / Real.sqrt (3*Real.exp 1)) by ring] at hc
    linarith
  filter_upwards [Signs.equation53.eventually (lt_mem_nhds he),angle_range,
    eventually_gt_atTop 0] with D h hl hD
  have hs : (0:ℝ) < Real.sqrt D := by positivity
  let δ := Latin.profile D (angle D) - (1/2 + c / Real.sqrt D)
  have hδ : 0 < δ := by
    rw [show δ = 1/2 * Signs.factor D (1 / Real.sqrt 3) - c / Real.sqrt D by
      unfold δ Latin.profile angle Signs.factor;ring]
    apply sub_pos.mpr
    rw [div_lt_iff₀ hs]
    linarith only [h]
  refine ⟨spread D / δ^2,by unfold spread; positivity,?_⟩
  intro n T hb hm
  have ht := typical T (angle D) hb hl.1 hl.2 hm hδ
  rwa [show Latin.profile D (angle D) - δ = 1/2 + c / Real.sqrt D by unfold δ;ring] at ht

end Qatlib.Papers.QAOABddOcc14.MainResults.Joint
