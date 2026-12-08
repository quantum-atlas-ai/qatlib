/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The source fidelity SDP in arXiv:1207.5726v2, §§2.3 and 4,
with one-dimensional spaces and Stinespring factors zero and one. -/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.BddNormSDP12.MainResults

open scoped ComplexOrder

/-- The printed dual slack Ξ*Y−C on 1-dimensional input, output, and
environment, with Stinespring factors A₀=0 and A₁=1. -/
noncomputable def scalarDualSlack (a b y₀ y₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(a : ℂ), 0, 0, 0; 0, ((b - y₁ : ℝ) : ℂ), 0, 0;
     0, 0, (y₀ : ℂ), -(1 / 2); 0, 0, -(1 / 2), (y₁ : ℂ)]

/-- For the actual four-by-four slack, the source trace restriction
excludes every dual score less than 1/12. -/
theorem source_dual_trace_gap {a b y₀ y₁ : ℝ}
    (h : (scalarDualSlack a b y₀ y₁).PosSemidef)
    (htrace : a + b + y₀ + y₁ ≤ 3) : (1 / 12 : ℝ) ≤ a + b := by
  have ha := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 0))).1
  have hb := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 1))).1
  have h₁ := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 3))).1
  have hq := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg
    ![0, 0, ((1 / 6 : ℝ) : ℂ), 1])).1
  norm_num [scalarDualSlack, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Complex.mul_re, Complex.mul_im] at ha hb h₁ hq
  linarith

/-- The unrestricted printed scalar dual has feasible score δ for every
positive δ. Its slack is a positive multiple of a rank-one Gram matrix. -/
theorem source_dual_small_score {δ : ℝ} (hδ : 0 < δ) :
    (scalarDualSlack 0 δ (4 * δ)⁻¹ δ).PosSemidef := by
  let v : Fin 4 → ℂ := ![0, 0, -1, ((2 * δ : ℝ) : ℂ)]
  have hg := (Matrix.posSemidef_vecMulVec_self_star v).smul
    (show 0 ≤ (4 * δ)⁻¹ by positivity)
  convert hg using 1
  ext i j
  change scalarDualSlack 0 δ (4 * δ)⁻¹ δ i j = (4 * δ)⁻¹ • (v i * star (v j))
  fin_cases i <;> fin_cases j <;>
    norm_num [scalarDualSlack, v, Complex.real_smul, Complex.star_def]
  all_goals
    have hd : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    field_simp [hd]; ring

end Qatlib.Papers.BddNormSDP12.MainResults
