module

import Qatlib.Foundations.HilbertFrames.RadialMoments
import Mathlib.Tactic.NormNum

set_option warningAsError true

open MeasureTheory
open scoped ENNReal InnerProductSpace
open Qatlib.Foundations.HilbertFrames

example : (radialShell 3 2 : Set ℝ) = ∅ :=
  radialShell_eq_empty_of_lt (by norm_num)

/-- The support point of the Dirac measure lies on the closed single-radius shell. -/
private theorem one_mem_shell : (1 : ℝ) ∈ radialShell 1 1 := by
  change (1 : ℝ) ≤ ‖(1 : ℝ)‖ ∧ ‖(1 : ℝ)‖ ≤ (1 : ℝ)
  simp

example : IsProbabilityMeasure (normalizedRadialShell (Measure.dirac (1 : ℝ)) 1 1) := by
  have hm := Measure.dirac_apply_of_mem one_mem_shell
  exact isProbabilityMeasure_normalizedRadialShell _ _ _
    (by rw [hm]; exact one_ne_zero) (by rw [hm]; exact ENNReal.one_ne_top)

example :
    radialShellAverage (Measure.dirac (1 : ℝ)) 1 1 (fun x => ⟪(1 : ℝ), x⟫_ℝ ^ 2) +
      radialShellAverage (Measure.dirac (1 : ℝ)) 1 1
        (fun x => ‖transverseComponent (1 : ℝ) x‖ ^ 2) = 1 := by
  let μ : Measure ℝ := Measure.dirac 1
  change radialShellAverage μ 1 1 _ + radialShellAverage μ 1 1 _ = 1
  have hm : μ (radialShell 1 1) = 1 := Measure.dirac_apply_of_mem one_mem_shell
  have hrestrict : μ.restrict (radialShell 1 1) = μ := by
    classical
    simp [μ, restrict_dirac, one_mem_shell]
  have hnormalized : normalizedRadialShell μ 1 1 = μ := by
    simp [normalizedRadialShell, hrestrict, hm]
  rw [radialShellAverage_axial_add_transverse μ 1 1 1 (by simp)
    ((integrable_dirac (by simp)).integrableOn) ((integrable_dirac (by simp)).integrableOn)]
  rw [← integral_normalizedRadialShell, hnormalized]
  simp [μ]
