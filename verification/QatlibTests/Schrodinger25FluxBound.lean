/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Schrodinger25.MainResults.Truncation.FluxBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Set
open Qatlib.Papers.Schrodinger25.MainResults.Truncation
open Qatlib.Papers.Schrodinger25.MainResults.Truncation

noncomputable section

/-- A unit-height profile with compact support covering all three paths. -/
private def profile : ℝ → ℂ := (Icc (-1 : ℝ) 1).indicator (fun _ => 1)

/-- The squared norm of the profile is its real-valued indicator. -/
private theorem profile_sq_integrable : Integrable (fun p => ‖profile p‖ ^ 2) := by
  have h : (fun p => ‖profile p‖ ^ 2) = (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
    funext p
    by_cases hp : p ∈ Icc (-1 : ℝ) 1 <;> simp [profile, hp]
  rw [h, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const measure_Icc_lt_top.ne

/-- A single right-moving mode exercises both nonperiodic boundaries and periodic wrap. -/
example :
    (|∫ t in (0 : ℝ)..(1 / 2), fluxTrace profile (fun _ : Unit => 1) (fun _ => 1) t 0| ≤
      initialMass profile (fun _ : Unit => 1) (Iic 0) ∧
     |∫ t in (0 : ℝ)..(1 / 2), fluxTrace profile (fun _ : Unit => 1) (fun _ => 1) t 1| ≤
      initialMass profile (fun _ : Unit => 1) (Ici (1 / 2))) ∧
     |∫ t in (0 : ℝ)..(1 / 2), fluxTraceW profile (fun _ : Unit => 1) (fun _ => 1) 0 1 t 0| ≤
      initialMass profile (fun _ : Unit => 1) (Icc 0 0) +
        initialMass profile (fun _ : Unit => 1) (Icc (1 / 2) 1) := by
  constructor
  · have h := boundary_flux_le_initial_mass profile (fun _ : Unit => 1) (fun _ => 1)
      0 1 1 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by intro j; norm_num) (fun _ => le_rfl)
      profile_sq_integrable.integrableOn profile_sq_integrable.integrableOn
    norm_num at h ⊢
    exact h
  · have h := periodic_boundary_flux_le_initial_mass profile
      (fun _ : Unit => 1) (fun _ => 1) 0 1 1 0 (1 / 2)
      (by norm_num) (by norm_num) (by intro j; norm_num) (fun _ => le_rfl)
      (by norm_num) (by norm_num)
      profile_sq_integrable.integrableOn profile_sq_integrable.integrableOn
    norm_num at h ⊢
    exact h

/-- The left boundary actually carries positive flux for this profile. -/
example :
    (∫ t in (0 : ℝ)..(1 / 2), fluxTrace profile (fun _ : Unit => 1) (fun _ => 1) t 0) =
      1 / 2 := by
  calc
    _ = ∫ _t in (0 : ℝ)..(1 / 2), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hm : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp [fluxTrace, Qatlib.Papers.Schrodinger25.MainResults.charSolution, profile, hm]
    _ = _ := by norm_num
