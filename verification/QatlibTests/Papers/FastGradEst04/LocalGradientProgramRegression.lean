/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FastGradEst04.C2GradientAlg.LocalGradientProgram

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.SignalPrimitive.GridGradient
open Qatlib.Concepts.GradientOracle.ReadoutWindow
open Qatlib.Concepts.GradientOracle.ValueKickback
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FastGradEst04.C2GradientAlg
open scoped Classical

noncomputable section

example (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (H : ℝ)
    (hf : ContDiffOn ℝ 2 f (Metric.ball x 1))
    (hH : ∀ y ∈ Metric.ball x 1, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ H)
    (hg : ∀ j : Fin 1, |(fderiv ℝ f x) (EuclideanSpace.single j 1)| ≤ 1 / 4) :
    let hM : 0 < (1024 : ℕ) := by decide
    let m := ((1024 : ℕ) : ℝ)
    let φ := fun z => m / 1 * f (x + gradientGridOffset 1 1024 1 z)
    let v := gradientValueRoundedTable 1 1024 1024 φ
    let S := Finset.univ.filter (fun z => ∀ j : Fin 1,
      |signedGridValue 1024 (z j) - (fderiv ℝ f x) (EuclideanSpace.single j 1)| ≤ 1 / 8)
    let W := gradientValueProgram 1 1024 1024
    MeasureProb (Run (gradientValueOracle 1024 v) W
      (TensorState (Ket (gradientZero 1 1024 hM)) (Ket 1))) (S ×ˢ Finset.univ) ≥
      1 - 16 * ((1 : ℕ) : ℝ) / (m * (1 / 8 : ℝ)) -
        Real.pi * m * H * 1 * ((1 : ℕ) : ℝ) / 2 - 2 * Real.pi / m ∧
    QueryCount W = 1 ∧ GateCount W = 3 := by
  have hgrid (z : GradientGrid 1 1024) :
      x + gradientGridOffset 1 1024 1 z ∈ Metric.ball x 1 := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hs := gradient_grid_offset_norm_sq 1 1024 (by decide) 1 z
    by_contra! hn
    have hl : (1 : ℝ) ≤ ‖gradientGridOffset 1 1024 1 z‖ ^ 2 := calc
      1 = (1 : ℝ) ^ 2 := (one_pow _).symm
      _ ≤ _ := pow_le_pow_left₀ zero_le_one hn 2
    norm_num at hs
    have hbad : (1 : ℝ) ≤ 1 / 4 := hl.trans hs
    norm_num at hbad
  exact local_numerical_gradient 1 1024 1024 (by decide) f (Metric.ball x 1)
    x H 1 (1 / 8) Metric.isOpen_ball (convex_ball _ _) hf hH
    (Metric.mem_ball_self (by norm_num)) hgrid (by decide) (by norm_num)
    (by norm_num) (by norm_num) hg
