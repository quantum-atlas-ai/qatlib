/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.UnitaryPath
public import Qatlib.Papers.AdiabPower02.MainResults.InterpolationEvolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Embedding the ordered propagator in the interval formulation

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {T t a b δ : ℝ}
variable {H G U V : ℝ → Matrix I I ℂ}


namespace Comparison

open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

/-- The paper's propagator with generator i H and the negative sign
in the derivative of the ordered exponential. -/
def run (H : ℝ → Matrix I I ℂ) :=
  orderedEvolution (fun t => Complex.I • H t) 0

/-- Differential equation for a continuous path at arbitrary real times. -/
theorem equation (h : Continuous H) (t : ℝ) :
    HasDerivAt (run H) (-(Complex.I • (H t * run H t))) t := by
  have he := orderedEvolution_hasDerivAt (fun u => Complex.I • H u)
    (h.const_smul Complex.I) 0 t
  rwa [smul_mul_assoc] at he

/-- The continuous-path propagator is an absolutely continuous solution, so
the almost-everywhere comparison applies to it even against a discontinuous path. -/
theorem solves (h : Continuous H) (hh : ∀ t ∈ Icc 0 T, (H t).IsHermitian) :
    Solves H (run H) T := by
  have hd : Differentiable ℝ (run H) := fun t => (equation h t).differentiableAt
  have hf : ContDiff ℝ 1 (run H) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hd,?_⟩
    rw [show deriv (run H) = fun t => -(Complex.I • (H t * run H t))
      from funext fun t => (equation h t).deriv]
    exact ((h.mul hd.continuous).const_smul Complex.I).neg
  exact ⟨orderedEvolution_self _ _,hf.contDiffOn.absolutelyContinuousOnInterval,
    Eventually.of_forall fun t ht => ⟨hh _ ht,equation h t⟩⟩

/-- The physical affine path requires only Hermitian endpoints. -/
theorem affine {A B : Matrix I I ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) (T : ℝ) :
    Solves (Theorem1.adiabaticPath A B T) (run (Theorem1.adiabaticPath A B T)) T :=
  solves (Theorem1.continuous_adiabaticPath A B T)
    (fun t _ => Theorem1.adiabaticPath_isHermitian _ _ _ ha hb t)

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
