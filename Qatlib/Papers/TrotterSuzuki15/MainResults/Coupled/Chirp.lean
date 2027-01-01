/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Multiply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong Hilbert-norm error estimate for unbounded position phases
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

variable {a : Configuration M → ℝ}

/-- Multiplying the wave function by a unit phase is a surjective
isometry of the common domain with its Hilbert norm. -/
def chirp (a : Configuration M → ℝ) (h : a.HasTemperateGrowth) (s : ℝ) : Gate (Wave M) where
  toFun := multiply (factor a s) (factor_growth h s)
  invFun := multiply (factor a (-s)) (factor_growth h (-s))
  left_inv := by
    intro f
    apply Wave.ext
    intro x
    rw [multiply_eval,multiply_eval,← mul_assoc,← factor_add,neg_add_cancel]
    simp [factor]
  right_inv := by
    intro f
    apply Wave.ext
    intro x
    rw [multiply_eval,multiply_eval,← mul_assoc,← factor_add,add_neg_cancel]
    simp [factor]
  map_add' := (multiply (factor a s) (factor_growth h s)).map_add
  map_smul' := (multiply (factor a s) (factor_growth h s)).map_smul
  norm_map' := by
    intro f
    have he (x : Configuration M) :
        ‖(multiply (factor a s) (factor_growth h s) f) x‖ = ‖f x‖ := by
      rw [multiply_eval,norm_mul,factor_norm,one_mul]
    exact le_antisymm (Wave.mono fun x => (he x).le) (Wave.mono fun x => (he x).ge)

/-- Pointwise action of the physical potential pulse. -/
@[simp] theorem chirp_eval (h : a.HasTemperateGrowth) (s : ℝ) (f : Wave M)
    (x : Configuration M) : chirp a h s f x = factor a s x * f x :=
  multiply_eval (factor_growth h s) f x

/-- Zero duration gives the identity on the entire domain. -/
theorem chirp_zero (h : a.HasTemperateGrowth) (f : Wave M) : chirp a h 0 f = f := by
  apply Wave.ext
  intro x
  simp [factor]

/-- The real duration is an additive group parameter. -/
theorem chirp_add (h : a.HasTemperateGrowth) (s t : ℝ) (f : Wave M) :
    chirp a h (s+t) f = chirp a h s (chirp a h t f) := by
  apply Wave.ext
  intro x
  rw [chirp_eval,chirp_eval,chirp_eval,factor_add,mul_assoc]

/-- A uniform quadratic remainder for a purely imaginary exponent,
valid for large as well as small values of the potential. -/
theorem scalar_remainder (u : ℝ) :
    ‖Complex.exp ((u:ℂ)*Complex.I) - 1 - (u:ℂ)*Complex.I‖ ≤ 3*u^2 := by
  let z := (u:ℂ)*Complex.I
  have h : ‖z‖ = |u| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have he : ‖Complex.exp z‖ = 1 := by simp [z,Complex.norm_exp]
  change ‖Complex.exp z - 1 - z‖ ≤ _
  rcases le_total ‖z‖ 1 with hs|hs
  · refine (Complex.norm_exp_sub_one_sub_id_le hs).trans ?_
    rw [h,sq_abs]
    nlinarith [sq_nonneg u]
  have hu : 1 ≤ |u| := hs.trans h.le
  refine (norm_sub_le _ _).trans ?_
  have hh := norm_sub_le (Complex.exp z) 1
  rw [he,norm_one] at hh
  rw [h,← sq_abs]
  nlinarith

/-- Quadratic phase error in the Hilbert norm. The majorant is
finite on each Schwartz input, including for unbounded potentials. -/
theorem chirp_remainder (h : a.HasTemperateGrowth) (s : ℝ) (f : Wave M) :
    ‖chirp a h s f - chirp a h 0 f - s • (Complex.I • observable a h f)‖ ≤
      3*s^2 * ‖observable (fun x => a x ^ 2) (h.pow 2) f‖ := by
  refine Wave.dominated (by positivity) (fun x => ?_)
  let z := ((s*a x:ℝ):ℂ)*Complex.I
  have he : (chirp a h s f - chirp a h 0 f - s • (Complex.I • observable a h f)) x =
      (Complex.exp z - 1 - z)*f x := by
    simp only [chirp_zero,sub_eval,chirp_eval,real_eval,complex_eval,observable_eval,z,
      factor,Complex.ofReal_mul]
    ring
  rw [he,norm_mul,observable_eval,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (scalar_remainder (s*a x)) (norm_nonneg _)).trans_eq
    (by ring)

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
