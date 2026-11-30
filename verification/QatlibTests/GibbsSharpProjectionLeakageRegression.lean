/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage

@[expose] public section


set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.GibbsSource.FormAlgebra
open Qatlib.Concepts.GibbsSource.CkgBounds
open Qatlib.Concepts.GibbsSource.SpectralGeom
open Qatlib.Concepts.GibbsSource.SpectralGeom.ResidualTransport
open Qatlib.Concepts.GibbsSource.SpectralGeom.SharpProjectionLeakage
open scoped BigOperators MatrixOrder ComplexOrder

/-! Sharp complex-Hilbert-space leakage consumers, with exact rational budgets,
nonreal inputs, empty/full projection endpoints, and the required amplitude clamp.
The rational budgets are scalar certificate interfaces. -/

namespace GibbsSharpProjectionLeakageRegression

/-- Zero error returns the original probability. -/
example : sharpLeakage 0 ((7:ℝ)/10)=7/10 :=
  sharpLeakage_zero (by norm_num)

/-- The closed error boundary includes total rotation. -/
example : sharpLeakage 1 ((7:ℝ)/10)=0 := sharpLeakage_one _

/-- A probability below the squared angle budget must be clamped to zero. -/
example : sharpLeakage ((3:ℝ)/5) (1/100)=0 :=
  sharpLeakage_eq_zero_of_le_sq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Squaring a negative amplitude without the clamp gives a false positive. -/
example :
    sharpLeakage ((3:ℝ)/5) 0=0 ∧
      (Real.sqrt (1-((3:ℝ)/5)^2)*Real.sqrt 0-
        ((3:ℝ)/5)*Real.sqrt (1-0))^2=9/25 := by
  constructor
  · exact sharpLeakage_eq_zero_of_le_sq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · norm_num

/-- A positive-amplitude exact scalar instance. -/
example : sharpLeakage ((3:ℝ)/5) (16/25)=49/625 := by
  have h16 : Real.sqrt ((16:ℝ)/25)=4/5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h9 : Real.sqrt ((9:ℝ)/25)=3/5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [sharpLeakage,h16,h9]

/-- A complex phase is admitted in the empty-band endpoint. -/
example : sharpLeakage 0 1≤‖Complex.I-(0 : ℂ →L[ℂ] ℂ) Complex.I‖^2 := by
  exact uniform_sharp_leakage (ContinuousLinearMap.id ℂ ℂ)
    (ContinuousLinearMap.id ℂ ℂ) (0 : ℂ →L[ℂ] ℂ)
    (IsSelfAdjoint.one _) (fun x => rfl) (IsSelfAdjoint.one _) (fun x => rfl)
    (IsSelfAdjoint.zero _) (by simp) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp)
    (fun x _ => by simp) Complex.I (by simp) rfl

/-- The full-band endpoint has zero leakage, without requiring a positive gap. -/
example : sharpLeakage 0 0≤
    ‖Complex.I-(ContinuousLinearMap.id ℂ ℂ) Complex.I‖^2 := by
  exact uniform_sharp_leakage (ContinuousLinearMap.id ℂ ℂ)
    (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ)
    (IsSelfAdjoint.one _) (fun x => rfl) (IsSelfAdjoint.one _) (fun x => rfl)
    (IsSelfAdjoint.one _) (fun x => rfl) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp)
    (fun x _ => by simp) Complex.I (by simp) rfl

/-- Zero low-rank projections are legal in the pointwise geometry. -/
example : sharpLeakage 0 (‖(0 : ℂ →L[ℂ] ℂ) Complex.I‖^2)≤
    ‖(0 : ℂ →L[ℂ] ℂ) Complex.I‖^2 :=
  sharpLeakage_le_projection_norm_sq (0 : ℂ →L[ℂ] ℂ) 0
    (IsSelfAdjoint.zero _) (by simp) (IsSelfAdjoint.zero _) (by simp)
    (by norm_num) (by norm_num) (by simp) Complex.I (by simp)

/-- Plain budget for the stated finite source data. -/
theorem plain_budget :
    (429431:ℝ)/1000000<sharpLeakage (1/300000) (42943459/100000000) := by
  have h := square_budget_le_sharpLeakage (eps := (1:ℝ)/300000)
    (a := (42943459:ℝ)/100000000) (A := (6553125:ℝ)/10000000) (B := (757:ℝ)/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num) h

/-- Damped budget for the stated finite source data. -/
theorem damped_budget :
    (429433:ℝ)/1000000<sharpLeakage (1/1200000) (42943459/100000000) := by
  have h := square_budget_le_sharpLeakage (eps := (1:ℝ)/1200000)
    (a := (42943459:ℝ)/100000000) (A := (6553125:ℝ)/10000000) (B := (757:ℝ)/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by norm_num) h


end GibbsSharpProjectionLeakageRegression
