/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QDynamics10.MainResults.OdeCompare
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # Satisfiable constant and nonconstant positive-envelope tests -/

set_option autoImplicit false
noncomputable section
namespace QatlibTests.Papers.QDynamics10.OdeRows
open Qatlib.Papers.QDynamics10.MainResults

/-- A positive constant envelope satisfies both corrected comparisons with zero derivative bound. -/
theorem constantProfile : (1 : ℝ)/(1+0^2*1*1) ≤ 1 ∧ (1 : ℝ) ≤ 1/(1-0^2*1*1) := by
  have h := OdeCompare.compare (fun _ : ℝ => 1) 0 0 1 (by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => differentiableAt_const 1)
    (fun _ _ => by simp) (by norm_num)
  exact h

/-- The genuine nonconstant exponential profile instantiates the corrected core on a positive-length interval. -/
theorem exponential : (2 : ℝ)/3 ≤ Real.exp (1/2) ∧ Real.exp (1/2) ≤ 2 := by
  have hb : ∀ x ∈ Set.Icc (0 : ℝ) (0+1/2),
      |deriv Real.exp x| ≤ (1 : ℝ)^2*Real.exp x^2 := by
    intro x hx
    rw [Real.deriv_exp, abs_of_pos (Real.exp_pos x)]
    have h := Real.one_le_exp_iff.mpr hx.1
    nlinarith
  have h := OdeCompare.compare Real.exp 1 0 (1/2) (by norm_num)
    (fun x _ => Real.exp_pos x) (fun x _ => Real.differentiableAt_exp)
    hb (by norm_num)
  norm_num at h ⊢
  exact h

end QatlibTests.Papers.QDynamics10.OdeRows
