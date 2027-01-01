/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Temperate observables and phases on the common Schwartz domain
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

/-- Pointwise action of subtraction on the invariant domain. -/
@[simp] theorem sub_eval (f g : Wave M) (x : Configuration M) :
    (f-g) x = f x - g x := rfl

/-- Pointwise action of complex scaling. -/
@[simp] theorem complex_eval (z : ℂ) (f : Wave M) (x : Configuration M) :
    (z • f) x = z*f x := rfl

/-- Scalar multiplication in the real normed-space structure on D. -/
@[simp] theorem real_eval (r : ℝ) (f : Wave M) (x : Configuration M) :
    (r • f) x = (r:ℂ)*f x := by rw [← Complex.coe_smul,complex_eval]

/-- A uniform pointwise majorant, with the constant pulled outside
the L² norm. -/
theorem Wave.dominated {f g : Wave M} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c*‖g x‖) : ‖f‖ ≤ c*‖g‖ := by
  have he : ‖f‖ ≤ ‖c • g‖ := Wave.mono fun x => by
    rw [real_eval,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    exact h x
  rwa [norm_smul,Real.norm_of_nonneg hc] at he

/-- Multiplication by a complex function of temperate growth. -/
def multiply (a : Configuration M → ℂ) (_h : a.HasTemperateGrowth) : Operator (Wave M) :=
  (SchwartzMap.smulLeftCLM ℂ a).toLinearMap

/-- Evaluation of a multiplier as an ordinary complex product. -/
@[simp] theorem multiply_eval {a : Configuration M → ℂ} (h : a.HasTemperateGrowth)
    (f : Wave M) (x : Configuration M) : multiply a h f x = a x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply h f.raw x

/-- A real multiplication observable on Schwartz functions. -/
def observable (a : Configuration M → ℝ) (h : a.HasTemperateGrowth) : Operator (Wave M) :=
  multiply (fun x => (a x:ℂ)) (Complex.hasTemperateGrowth_ofReal.comp h)

/-- A real multiplication observable has the indicated pointwise action. -/
@[simp] theorem observable_eval {a : Configuration M → ℝ} (h : a.HasTemperateGrowth)
    (f : Wave M) (x : Configuration M) : observable a h f x = (a x:ℂ) * f x :=
  multiply_eval _ f x

/-- Pointwise unit phases associated to a real potential. -/
def factor (a : Configuration M → ℝ) (s : ℝ) (x : Configuration M) :=
  Complex.exp (((s*a x:ℝ):ℂ)*Complex.I)

/-- Every such phase has modulus one. -/
theorem factor_norm (a : Configuration M → ℝ) (s : ℝ) (x : Configuration M) :
    ‖factor a s x‖ = 1 := by simp [factor,Complex.norm_exp]

/-- Adding durations multiplies the two phases pointwise. -/
theorem factor_add (a : Configuration M → ℝ) (s t : ℝ) (x : Configuration M) :
    factor a (s+t) x = factor a s x * factor a t x := by
  simp only [factor,add_mul,Complex.ofReal_add,Complex.exp_add]

/-- Phases of real temperate potentials preserve the whole domain. -/
theorem factor_growth {a : Configuration M → ℝ} (h : a.HasTemperateGrowth) (s : ℝ) :
    (factor a s).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_exp_mul_I.comp ((Function.HasTemperateGrowth.const s).mul h)

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
