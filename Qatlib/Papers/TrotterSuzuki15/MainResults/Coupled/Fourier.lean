/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Coordinate
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact Fourier image of each physical momentum direction
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Schrodinger
open UniformSpace (Completion)
open MeasureTheory
variable {M : ℕ}

open scoped FourierTransform

/-- The ordinary Fourier transform preserves Schwartz functions
and is an exact isometry in the physical norm by Plancherel. -/
def transform (M : ℕ) : Gate (Wave M) where
  toLinearEquiv := FourierTransform.fourierEquiv ℂ (SchwartzMap (Configuration M) ℂ)
  norm_map' f := SchwartzMap.norm_fourier_toL2_eq f.raw

/-- The normalization of the mathematical Fourier transform is
kept explicit in the momentum-coordinate identity. -/
theorem transform_derivative (i : Fin M) (f : Wave M) :
    transform M (derivative i f) =
      (2*(Real.pi:ℂ)*Complex.I) • position i (transform M f) := by
  have h := SchwartzMap.fourier_lineDerivOp_eq f.raw (unit i)
  have he : (position i (transform M f)).raw =
      SchwartzMap.smulLeftCLM ℂ (fun x => inner ℝ x (unit i)) (𝓕 f.raw) :=
    SchwartzMap.smulLeftCLM_ofReal ℂ (coordinate i).hasTemperateGrowth (𝓕 f.raw)
  rw [← he] at h
  exact h

/-- Fourier conjugation sends −i times the partial derivative to
2π times the corresponding multiplication coordinate. -/
theorem transform_momentum (i : Fin M) (f : Wave M) :
    transform M (momentum i f) = ((2*Real.pi:ℝ):ℂ) • position i (transform M f) := by
  rw [momentum,LinearMap.smul_apply,map_smul,transform_derivative,← mul_smul]
  have he : -Complex.I*(2*(Real.pi:ℂ)*Complex.I) = ((2*Real.pi:ℝ):ℂ) := by
    push_cast
    calc
      _ = -(2*(Real.pi:ℂ))*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I,mul_neg_one,neg_neg]
  rw [he]

/-- Momentum components commute, as verified in the common
Schwartz domain by their exact Fourier images. -/
theorem momenta_commute (i j : Fin M) : ad (momentum i) (momentum j) = 0 := by
  apply LinearMap.ext
  intro f
  change momentum i (momentum j f) - momentum j (momentum i f) = 0
  apply sub_eq_zero.mpr
  apply (transform M).injective
  rw [transform_momentum,transform_momentum,transform_momentum,transform_momentum,
    map_smul,map_smul]
  have h : position i * position j = position j * position i :=
    sub_eq_zero.mp (positions_commute i j)
  exact congrArg (fun Y : Operator (Wave M) =>
    ((2*Real.pi:ℝ):ℂ) • (((2*Real.pi:ℝ):ℂ) • Y (transform M f))) h

/-- The quadratic momentum generator is the Fourier conjugate
of the position square with the matching time scale (2π)². -/
theorem transform_square (i : Fin M) (f : Wave M) :
    transform M (square (momentum i) f) =
      ((2*Real.pi)^2 : ℝ) • square (position i) (transform M f) := by
  simp only [square,LinearMap.smul_apply,Module.End.mul_apply,map_smul,transform_momentum,
    ← Complex.coe_smul,Complex.ofReal_pow,← mul_smul]
  congr 1
  ring

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
