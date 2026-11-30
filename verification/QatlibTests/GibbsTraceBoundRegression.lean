/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelTraceCap

@[expose] public section


set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.GibbsSource.FormAlgebra
open Qatlib.Concepts.GibbsSource.TraceBounds
open Qatlib.Papers.GibbsSampl26.FiniteModels
open ThreeLevelCluster ThreeLevelInvariant ThreeLevelTraceCap
open Matrix MeasureTheory
open scoped BigOperators

example (s : ℝ) : gaussianGain s ^ 2 + gaussianGain (-s) ^ 2 ≤ 2 :=
  gaussianGain_pair_sq_le_two s

-- A signed gain alone need not contract; the Hermitian pair is essential.
example : (1 : ℝ) < gaussianGain 1 := by
  change (1 : ℝ) < Real.exp (-(1 : ℝ)^2/8+1/4)
  exact Real.one_lt_exp_iff.mpr (by norm_num)

example (G : Operator 4) (hG : 0 < (hsInner G G).re) :
    (∑ i, ∑ j, (hsInner (center G (matUnit i j 1))
      (center G (matUnit i j 1))).re) = 15 := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ)^2-1=15 by norm_num] using sum_center_matrixUnit_normSq G hG

example (σ : Perm) (E : Fin 3 → ℝ) :
    Qatlib.Concepts.GibbsSource.SpectralGeom.sourceTrace (plainParent σ E) ≤ 16 :=
  plainParent_trace_le_sixteen σ E

example (σ : Perm) (β S s : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i, ∑ j, clockEnergy σ β S s μ (matUnit i j 1)) ≤ 16 :=
  threeLevel_clockEnergy_trace_le_sixteen σ β S s μ

example (σ : Perm) (β S s : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ X : Operator 4, hsInner (gibbsRoot σ (lowEnergies S s)) X = 0 ∧
      0 < hsSquare X ∧ clockEnergy σ β S s μ X ≤ (16/15 : ℝ) * hsSquare X :=
  threeLevel_clockEnergy_trial σ β S s μ

-- At zero beta this is the finite division-totalized clock extension.
example (σ : Perm) (S s : ℝ) :
    ∃ X : Operator 4, hsInner (gibbsRoot σ (lowEnergies S s)) X = 0 ∧
      0 < hsSquare X ∧ clockEnergy σ 0 S s (Measure.dirac 0) X ≤ (16/15 : ℝ) * hsSquare X :=
  threeLevel_clockEnergy_trial σ 0 S s (Measure.dirac 0)

example : ¬(1 < (1 : ℕ)) := by decide
