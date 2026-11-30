/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation

@[expose] public section


/-! Strict consumers of the fixed complex three-projector population bound.
The actual six Pauli sources, both zero-spacing faces, and nonreal population
inputs are retained. A relaxed gain counterexample checks the scalar boundary.
-/

set_option warningAsError true
set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Papers.GibbsSampl26.FiniteModels
open ThreeLevelCluster ThreeLevelInvariant ThreeLevelFullCubePopulation
open Matrix

namespace GibbsThreeLevelPopulationRegression

/-- The original source energy is controlled on every complex population matrix. -/
example (σ : Perm) (S s : ℝ) (hS : 0 ≤ S) (hs : 0 ≤ s) (v : Fin 3 → ℂ) :
    plainEnergy σ S s (population σ v) ≤
      (5 / 3 : ℝ) * invariantMass σ S s (population σ v) :=
  population_energy_le_five_thirds σ S s hS hs _ (fastPart_population σ v)

/-- A literal nonreal population input consumes the low collision face without PSD data. -/
example (s : ℝ) (hs : 0 ≤ s) :
    plainEnergy (Equiv.refl (Fin 3)) 0 s
        (population (Equiv.refl (Fin 3)) ![1, Complex.I, 2 + Complex.I]) ≤
      (5 / 3 : ℝ) * invariantMass (Equiv.refl (Fin 3)) 0 s
        (population (Equiv.refl (Fin 3)) ![1, Complex.I, 2 + Complex.I]) :=
  population_energy_le_five_thirds _ 0 s (by norm_num) hs _ (fastPart_population _ _)

/-- The other zero-spacing face uses the same original sources and theorem. -/
example (S : ℝ) (hS : 0 ≤ S) (v : Fin 3 → ℂ) :
    plainEnergy ThreeLevelOrder120.order120 S 0
        (population ThreeLevelOrder120.order120 v) ≤
      (5 / 3 : ℝ) * invariantMass ThreeLevelOrder120.order120 S 0
        (population ThreeLevelOrder120.order120 v) :=
  population_energy_le_five_thirds _ S 0 hS (by norm_num) _ (fastPart_population _ _)

/-- Dropping the physical second-gain bound invalidates the population constant. -/
example : ¬ (orderedWeight (Equiv.refl (Fin 3)) 1 * Complex.normSq (1 : ℂ) +
      orderedWeight (Equiv.refl (Fin 3)) 2 * Complex.normSq (2 : ℂ) ≤
        20 * Complex.normSq (1 : ℂ)) := by
  norm_num [orderedWeight, edgeWeight, baseWeight, Complex.normSq_apply]

end GibbsThreeLevelPopulationRegression
