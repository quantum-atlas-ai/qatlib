/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.CycleModel
public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.MomentModel
public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.PrintedScale

@[expose] public section


/-! # Complete historical cycle and moment targets at their concrete model boundaries -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory
namespace QatlibTests.Papers.LinearOptics10.MomentRows
open Qatlib.Concepts.CountingClasses.ClassTransport
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open Qatlib.Foundations.ProbabilityCore.Concentration

/-- The entire historical Proposition 55 is false with its original nontrivial-cycle count. -/
theorem cyclesReject : ¬(∀ n c : ℕ, 1 ≤ c →
    (∑ sigma : Equiv.Perm (Fin n), (c : ℝ)^CycleCount.nontrivCycles sigma) /
      (n.factorial : ℝ) = ((n+c-1).choose (c-1) : ℝ)) :=
  CycleModel.legacyRefuted

/-- The entire historical Theorem 57 is false with the exact old uniform graph average. -/
theorem momentsReject : ¬(∀ n k : ℕ, 1 ≤ k →
    (∫ X : Fin n → Fin n → ℂ,
      EmptyBoundary.permMomentVar X ^ k * loGaussianMatDensity n X ∂volume) =
        MomentModel.legacyMk n k) := MomentModel.legacyRefuted

/-- The actual scalar moment grows factorially while the historical graph mean stays one. -/
theorem scalarThird :
    (∫ X : Fin 1 → Fin 1 → ℂ,
      EmptyBoundary.permMomentVar X ^ 3 * loGaussianMatDensity 1 X ∂volume) = 6 ∧
    MomentModel.legacyMk 1 3 = 1 := by
  rw [MomentModel.oneModeMoment, MomentModel.legacyOne]
  norm_num

/-- The scalar real-exponent family includes the negative admissible exponent minus one half. -/
theorem negativePower :
    MomentModel.detMoment 1 (-1/2) = Real.Gamma (1/2) := by
  convert MomentModel.oneDetPower (-1/2) (by norm_num) using 1
  norm_num

/-- The exact-data phase error remains principal, so wrapping cannot repair this scale example. -/
theorem scaleReject :
    |PrintedScale.estimate 1 5 1 1 0 - Real.pi/2| ≤ Real.pi ∧
    ¬(|PrintedScale.estimate 1 5 1 1 0 - Real.pi/2| ≤
      |(0 : ℝ)-0| + 1.37*Real.sqrt (1/100)*(2*Real.sqrt (1/1)+1)) :=
  ⟨PrintedScale.principalGap.2, PrintedScale.printedGap⟩

end QatlibTests.Papers.LinearOptics10.MomentRows
