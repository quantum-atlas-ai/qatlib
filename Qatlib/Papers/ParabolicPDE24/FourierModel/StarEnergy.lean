/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Energy of the multidimensional Fourier star system

Equations (29) and (30) couple every directional Fourier flux to the same
central heat coefficient. The off-diagonal terms exchange energy between
the central coefficient and the fluxes. The diagonal terms dissipate the
flux energy with the source's direction-dependent damping rates.

## References

* [JinLiu2024]
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.ParabolicPDE24

variable {ι : Type} [Fintype ι]

/-- The Fourier-mode value of the primary equation with one shared signal. -/
noncomputable def starSignalRHS (speed : ι → ℝ) (v : ι → ℂ) : ℂ :=
  ∑ j, -Complex.I * (speed j : ℂ) * v j

/-- The Fourier-mode value of a directional flux equation. -/
noncomputable def starFluxRHS (speed damping : ι → ℝ) (u : ℂ) (v : ι → ℂ) (j : ι) : ℂ :=
  -Complex.I * (speed j : ℂ) * u - (damping j : ℂ) * v j

/-- Total squared amplitude in one Fourier mode. -/
noncomputable def starEnergy (u : ℂ) (v : ι → ℂ) : ℝ :=
  Complex.normSq u + ∑ j, Complex.normSq (v j)

/-- Radial derivative of the squared amplitude in the direction `dz`. -/
noncomputable def radialRate (z dz : ℂ) : ℝ :=
  2 * (z.re * dz.re + z.im * dz.im)

private theorem normSq_hasDerivAt {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => Complex.normSq (f s)) (radialRate (f t) d) t := by
  have hr : HasDerivAt (fun s => (f s).re) d.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi : HasDerivAt (fun s => (f s).im) d.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hrate : d.re * (f t).re + (f t).re * d.re +
      (d.im * (f t).im + (f t).im * d.im) = radialRate (f t) d := by
    unfold radialRate
    ring
  have hsq := (hr.mul hr).add (hi.mul hi)
  rw [hrate] at hsq
  change HasDerivAt (fun s => (f s).re * (f s).re + (f s).im * (f s).im) _ t at hsq
  simpa only [Complex.normSq_apply] using hsq

private theorem radialRate_sum (z : ℂ) (dz : ι → ℂ) :
    radialRate z (∑ j, dz j) = ∑ j, radialRate z (dz j) := by
  have hr : (∑ j, dz j).re = ∑ j, (dz j).re := map_sum Complex.reCLM dz Finset.univ
  have hi : (∑ j, dz j).im = ∑ j, (dz j).im := map_sum Complex.imCLM dz Finset.univ
  simp only [radialRate, hr, hi, mul_add, Finset.mul_sum, Finset.sum_add_distrib]

/-- The actual star coupling cancels all transport contributions to the
total energy rate, leaving the sum of diagonal flux losses. -/
theorem starEnergy_rate (speed damping : ι → ℝ) (u : ℂ) (v : ι → ℂ) :
    radialRate u (starSignalRHS speed v) + ∑ j, radialRate (v j) (starFluxRHS speed damping u v j) =
      ∑ j, -(2 * damping j * Complex.normSq (v j)) := by
  rw [starSignalRHS, radialRate_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [starFluxRHS, radialRate, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Any trajectory of the source Fourier system satisfies the exact
dissipation identity at each time its component equations hold. -/
theorem starEnergy_hasDerivAt (speed damping : ι → ℝ)
    (u : ℝ → ℂ) (v : ℝ → ι → ℂ) (t : ℝ)
    (hu : HasDerivAt u (starSignalRHS speed (v t)) t)
    (hv : ∀ j, HasDerivAt (fun s => v s j) (starFluxRHS speed damping (u t) (v t) j) t) :
    HasDerivAt (fun s => starEnergy (u s) (v s))
      (∑ j, -(2 * damping j * Complex.normSq (v t j))) t := by
  have hflux : HasDerivAt (fun s => ∑ j, Complex.normSq (v s j))
      (∑ j, radialRate (v t j) (starFluxRHS speed damping (u t) (v t) j)) t :=
    HasDerivAt.fun_sum (fun j _ => normSq_hasDerivAt (hv j))
  rw [← starEnergy_rate speed damping (u t) (v t)]
  exact (normSq_hasDerivAt hu).add hflux

/-- Nonnegative damping makes the total squared amplitude nonincreasing.
Choosing `speed j = ξ j / ε j` and `damping j = (k j * ε j ^ 2)⁻¹`
specializes the theorem to equations (29) and (30). -/
theorem starEnergy_antitone (speed damping : ι → ℝ) (hd : ∀ j, 0 ≤ damping j)
    (u : ℝ → ℂ) (v : ℝ → ι → ℂ)
    (hu : ∀ t, HasDerivAt u (starSignalRHS speed (v t)) t)
    (hv : ∀ t j, HasDerivAt (fun s => v s j) (starFluxRHS speed damping (u t) (v t) j) t) :
    Antitone (fun t => starEnergy (u t) (v t)) := by
  have h t := starEnergy_hasDerivAt speed damping u v t (hu t) (hv t)
  apply antitone_of_deriv_nonpos (fun t => (h t).differentiableAt)
  intro t
  rw [(h t).deriv]
  exact Finset.sum_nonpos fun j _ =>
    neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) (hd j)) (Complex.normSq_nonneg _))

end Qatlib.Papers.ParabolicPDE24
