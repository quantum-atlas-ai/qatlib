/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DensityLaws
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantifying convergence of the data state in operator norm

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Foundations.PureStateMath.Reflection
variable [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}

namespace Ensemble

open scoped Matrix.Norms.L2Operator

/-- After the first step every residual matrix is a real multiple of a single
fixed difference. This is a matrix identity, including all data coherences. -/
theorem difference (h : Normalized ψ) (hp : 0 < mass M true ψ) (q : ℕ) :
    let P := outerProduct (direction M true ψ)
    reported M ψ (q+1) - P =
      (((1+mass M false ψ)/2 * (mass M false ψ ^ 2)^q : ℝ):ℂ) • (residual M ψ - P) := by
  dsimp only
  rw [resolved h hp,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_sub]
  abel

/-- The matrix error at every later step contracts by the square of the
original data error. -/
theorem contraction (h : Normalized ψ) (hp : 0 < mass M true ψ) (q : ℕ) :
    let P := outerProduct (direction M true ψ)
    reported M ψ (q+2) - P =
      ((mass M false ψ^2 : ℝ):ℂ) • (reported M ψ (q+1) - P) := by
  dsimp only
  rw [difference h hp (q+1),difference h hp q,smul_smul,← Complex.ofReal_mul,pow_succ]
  congr 2
  ring

/-- The law for the induced Euclidean operator norm has no hidden
dimension-dependent constant. -/
theorem norm_ratio (h : Normalized ψ) (hp : 0 < mass M true ψ) (q : ℕ) :
    let P := outerProduct (direction M true ψ)
    ‖reported M ψ (q+2) - P‖ = mass M false ψ^2 * ‖reported M ψ (q+1) - P‖ := by
  dsimp only
  rw [contraction h hp q,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

/-- The conditional state after any positive number of misses is a fixed
pure state of the joint system whenever that branch is possible. -/
theorem same_ray (h : Normalized ψ) (hd : 0 < mass M false ψ) (q : ℕ)
    (hv : 0 < total (live M ψ (q+1))) :
    (((total (live M ψ (q+1)) : ℝ) : ℂ)⁻¹) • outerProduct (live M ψ (q+1)) =
      outerProduct (post M ψ) := by
  have hn : (total (live M ψ (q+1)) : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have he : outerProduct (live M ψ (q+1)) =
      (total (live M ψ (q+1)) : ℂ) • outerProduct (post M ψ) := by
    rw [survivor M h,ray_density (post_unit h hd)]
  rw [he,smul_smul,inv_mul_cancel₀ hn,one_smul]

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
