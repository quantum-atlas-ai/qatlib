/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-time control of the reduced inverse

An exact identity factors the change of inverse through the
shifted Hamiltonian and the two spectral projections.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Filter Set
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

namespace Data
variable (D : Data E) {s t : ℝ}

omit [Nontrivial E] in
private theorem identity (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    D.R s-D.R t =
      D.R s*(D.Z t-D.Z s)*D.R t + D.R s*(D.P t-D.P s)+(D.P t-D.P s)*D.R t := by
  have hr : D.R s*D.Z s = 1-D.P s := (D.isolated s hs).reduced_shift
  have hl : D.Z t*D.R t = 1-D.P t := (D.isolated t ht).shift_reduced
  have h₁ : D.R s*D.P s = 0 := (D.isolated s hs).reduced_proj
  have h₂ : D.P t*D.R t = 0 := (D.isolated t ht).proj_reduced
  rw [mul_sub,sub_mul,mul_assoc _ (D.Z t),hl,hr,mul_sub _ (D.P t),
    sub_mul (D.P t),h₁,h₂]
  noncomm_ring

/-- The reduced inverse is Lipschitz on the entire closed interval.
The bound uses two inverse powers of the gap. -/
theorem inverse_change (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖D.R s-D.R t‖ ≤ 10*D.g⁻¹^2*‖D.B‖*‖s-t‖ := by
  have hg := D.positive
  have ha : ‖D.R s‖ ≤ D.g⁻¹ := (D.isolated s hs).reduced_le
  have hb : ‖D.R t‖ ≤ D.g⁻¹ := (D.isolated t ht).reduced_le
  have hz := D.shifted_change ht hs
  have hp := D.projection_change ht hs
  rw [norm_sub_rev t s] at hz hp
  have h₁ := (norm_mul_le (D.R s) (D.Z t-D.Z s)).trans
    (mul_le_mul ha hz (norm_nonneg _) (by positivity))
  have h₂ := (norm_mul_le _ (D.R t)).trans (mul_le_mul h₁ hb (norm_nonneg _) (by positivity))
  have h₃ := (norm_mul_le _ _).trans (mul_le_mul ha hp (norm_nonneg _) (by positivity))
  have h₄ := (norm_mul_le _ _).trans (mul_le_mul hp hb (norm_nonneg _) (by positivity))
  rw [D.identity hs ht]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₂ h₃)) h₄).trans_eq (by ring))

/-- Continuity at both endpoints follows from the two-time bound. -/
theorem continuous_P : ContinuousOn D.P (Icc (0:ℝ) 1) := by
  have hg := D.positive
  have h : LipschitzOnWith ⟨4*D.g⁻¹*‖D.B‖,by positivity⟩ D.P (Icc (0:ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul (fun s hs t ht => ?_)
    rw [dist_eq_norm,dist_eq_norm]
    exact D.projection_change hs ht
  exact h.continuousOn

/-- The reduced inverse is continuous up to both endpoints. -/
theorem continuous_R : ContinuousOn D.R (Icc (0:ℝ) 1) := by
  have hg := D.positive
  have h : LipschitzOnWith ⟨10*D.g⁻¹^2*‖D.B‖,by positivity⟩ D.R (Icc (0:ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul (fun s hs t ht => ?_)
    rw [dist_eq_norm,dist_eq_norm]
    exact D.inverse_change hs ht
  exact h.continuousOn

end Data

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
