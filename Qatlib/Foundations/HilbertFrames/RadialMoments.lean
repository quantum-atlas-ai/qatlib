/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# Conditional moments on radial shells

Scaling the restriction to a closed norm interval gives a probability measure
when the shell mass is positive and finite. For a unit axis, the shell average
of the squared radius splits into the axial and transverse averages under
integrability assumptions. The Fourier and curvelet estimates supplying masses
and moments for ball indicators or Gaussian shells are separate results.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Qatlib.Foundations.HilbertFrames

variable {H : Type*} [NormedAddCommGroup H]

/-- The points whose radius is in the given closed interval. -/
def radialShell (lower upper : ℝ) : Set H :=
  {x | lower ≤ ‖x‖ ∧ ‖x‖ ≤ upper}

/-- A reversed radius interval gives an empty shell. -/
theorem radialShell_eq_empty_of_lt {lower upper : ℝ} (h : upper < lower) :
    (radialShell lower upper : Set H) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact h.not_ge (hx.1.trans hx.2)

/-- The shell is measurable for the Borel measurable structure. -/
theorem measurableSet_radialShell [MeasurableSpace H] [BorelSpace H] (lower upper : ℝ) :
    MeasurableSet (radialShell lower upper : Set H) :=
  measurableSet_Icc.preimage measurable_norm

variable [MeasurableSpace H]

/-- Scale the radial shell restriction by the inverse shell mass in `ℝ≥0∞`. -/
noncomputable def normalizedRadialShell (μ : Measure H) (lower upper : ℝ) : Measure H :=
  (μ (radialShell lower upper))⁻¹ • μ.restrict (radialShell lower upper)

/-- The normalized shell has total mass one for a finite nonzero shell mass. -/
theorem normalizedRadialShell_univ (μ : Measure H) (lower upper : ℝ)
    (hzero : μ (radialShell lower upper) ≠ 0)
    (htop : μ (radialShell lower upper) ≠ ∞) :
    normalizedRadialShell μ lower upper Set.univ = 1 := by
  rw [normalizedRadialShell, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hzero htop

/-- A shell of positive finite mass gives a probability measure by normalization. -/
theorem isProbabilityMeasure_normalizedRadialShell (μ : Measure H) (lower upper : ℝ)
    (hzero : μ (radialShell lower upper) ≠ 0)
    (htop : μ (radialShell lower upper) ≠ ∞) :
    IsProbabilityMeasure (normalizedRadialShell μ lower upper) :=
  ⟨normalizedRadialShell_univ μ lower upper hzero htop⟩

/-- The integral over the shell divided by its real-valued mass, with totalized division.
It represents a conditional average when the shell mass is positive and finite. -/
noncomputable def radialShellAverage (μ : Measure H) (lower upper : ℝ) (f : H → ℝ) : ℝ :=
  (∫ x in radialShell lower upper, f x ∂μ) / μ.real (radialShell lower upper)

/-- Integration against the normalized shell equals the shell average. -/
theorem integral_normalizedRadialShell (μ : Measure H) (lower upper : ℝ) (f : H → ℝ) :
    (∫ x, f x ∂normalizedRadialShell μ lower upper) =
      radialShellAverage μ lower upper f := by
  rw [normalizedRadialShell, integral_smul_measure, radialShellAverage]
  simp [measureReal_def, div_eq_mul_inv, mul_comm]

/-- Two functions integrable on the shell add inside the shell average. -/
theorem radialShellAverage_add (μ : Measure H) (lower upper : ℝ) (f g : H → ℝ)
    (hf : IntegrableOn f (radialShell lower upper) μ)
    (hg : IntegrableOn g (radialShell lower upper) μ) :
    radialShellAverage μ lower upper (fun x => f x + g x) =
      radialShellAverage μ lower upper f + radialShellAverage μ lower upper g := by
  simp only [radialShellAverage]
  rw [integral_add hf hg, add_div]

variable [InnerProductSpace ℝ H]

/-- The component of a vector perpendicular to a unit axis. -/
def transverseComponent (axis x : H) : H :=
  x - ⟪axis, x⟫_ℝ • axis

/-- The axial and transverse squared shell averages sum to the squared-radius average. -/
theorem radialShellAverage_axial_add_transverse (μ : Measure H) (lower upper : ℝ)
    (axis : H) (haxis : ‖axis‖ = 1)
    (ha : IntegrableOn (fun x => ⟪axis, x⟫_ℝ ^ 2) (radialShell lower upper) μ)
    (ht : IntegrableOn (fun x => ‖transverseComponent axis x‖ ^ 2)
      (radialShell lower upper) μ) :
    radialShellAverage μ lower upper (fun x => ⟪axis, x⟫_ℝ ^ 2) +
      radialShellAverage μ lower upper (fun x => ‖transverseComponent axis x‖ ^ 2) =
      radialShellAverage μ lower upper (fun x => ‖x‖ ^ 2) := by
  rw [← radialShellAverage_add μ lower upper _ _ ha ht]
  congr 1
  funext x
  rw [transverseComponent, norm_sub_sq_real, real_inner_smul_right,
    real_inner_comm axis x, norm_smul, haxis, mul_one, Real.norm_eq_abs, sq_abs]
  ring

end Qatlib.Foundations.HilbertFrames
