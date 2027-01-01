/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Small-frequency estimates for a Bernoulli edge

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- A single Bernoulli characteristic function is bounded in modulus by one. -/
theorem coinPhase_le (p : unitInterval) (x : ℝ) : ‖coinPhase p x‖ ≤ 1 := by
  unfold coinPhase
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,unitExp_norm,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg p.2.1,abs_of_nonneg (sub_nonneg.mpr p.2.2)]
  linarith

/-- Exact characteristic function modulus. -/
theorem coinPhase_sq (p : unitInterval) (x : ℝ) :
    ‖coinPhase p x‖^2 = 1-2*(p:ℝ)*(1-p:ℝ)*(1-Real.cos x) := by
  rw [coinPhase,Complex.sq_norm,Complex.normSq_add,Complex.normSq_mul,Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq,unitExp_norm,Complex.normSq_ofReal,Complex.conj_ofReal,
    Complex.re_mul_ofReal,mul_comm ((p:ℝ):ℂ),Complex.re_mul_ofReal,unitExp_re]
  ring

/-- A quadratic decrease at frequencies no larger than one. -/
theorem coin_decay (hp : (p:ℝ) ≤ 1/2) (hx : |x| ≤ 1) :
    ‖coinPhase p x‖^2 ≤ 1-(p:ℝ)*x^2/8 := by
  have ht : |x| ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hu := Real.cos_le_one_sub_mul_cos_sq ht
  have he : 1/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four,Real.pi_pos]
  have hl : x^2/8 ≤ 1-Real.cos x := by linarith [mul_le_mul_of_nonneg_right he (sq_nonneg x)]
  have hv : (p:ℝ) ≤ 2*(p:ℝ)*(1-p:ℝ) := by nlinarith [p.2.1]
  rw [coinPhase_sq]
  linarith [mul_le_mul hv hl (by positivity)
    (show 0 ≤ 2*(p:ℝ)*(1-p:ℝ) from p.2.1.trans hv)]

/-- A reciprocal bound on the product avoids passing to any limiting
normal approximation. -/
theorem repeated_decay (hy : 0 ≤ x) (hb : 0 ≤ b) (he : x ≤ 1-b) (n : ℕ) :
    (1+(n:ℝ)*b)*x^n ≤ 1 := by
  have hs := one_add_mul_le_pow (a := b) (by linarith) n
  refine (mul_le_mul_of_nonneg_right hs (pow_nonneg hy n)).trans ?_
  rw [← mul_pow]
  apply pow_le_one₀ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left he hb]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
