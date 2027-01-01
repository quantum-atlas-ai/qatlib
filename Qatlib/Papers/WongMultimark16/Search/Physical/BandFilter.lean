/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Band
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selecting the two approximate directions from a common input

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {μ ν η : ℝ} {S : Submodule ℂ (EuclideanSpace ℂ V)} {h : H.IsHermitian}


open Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual


/-- Twice the spectral projection of the common vector onto one interval. -/
def isolate (h : H.IsHermitian) (μ η : ℝ) (x : EuclideanSpace ℂ V) :=
  select h (fun t => if |t-μ| < η then 2 else 0) x

/-- Exact support of the selected component. -/
theorem isolated (h : H.IsHermitian) (μ η : ℝ) (x : EuclideanSpace ℂ V) :
    InBand h μ η (isolate h μ η x) := by
  intro i hi
  rw [isolate,select_at,ite_eq_right hi.not_gt,zero_mul]

/-- A point inside one interval lies outside the other. -/
theorem second_far (hs : 2*η ≤ |μ-ν|) (he : |a-μ| < η) : η ≤ |a-ν| := by
  have hi := abs_add_le (μ-a) (a-ν)
  rw [sub_add_sub_cancel,abs_sub_comm μ a] at hi
  linarith

/-- Coordinate estimate inside or outside the selected interval. -/
theorem isolate_entry (h : H.IsHermitian) (x y : EuclideanSpace ℂ V)
    (hp : 0 < η) (hs : 2*η ≤ |μ-ν|) (i : V) :
    η^2 * ‖h.eigenvectorBasis.repr (isolate h μ η x - (x+y)) i‖^2 ≤
      (h.eigenvalues i-μ)^2 * ‖h.eigenvectorBasis.repr (x+y) i‖^2 +
      (h.eigenvalues i-ν)^2 * ‖h.eigenvectorBasis.repr (x-y) i‖^2 := by
  rw [map_sub,PiLp.sub_apply,isolate,select_at]
  split
  next hi =>
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have he := pow_le_pow_left₀ hp.le (second_far hs hi) 2
    rw [sq_abs] at he
    rw [map_add,map_sub,PiLp.add_apply,PiLp.sub_apply,
      show ∀ a b : ℂ, 2*a-(a+b) = a-b from fun _ _ => by ring]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  next hi =>
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [zero_mul,zero_sub,norm_neg]
    have he := pow_le_pow_left₀ hp.le (le_of_not_gt hi) 2
    rw [sq_abs] at he
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

/-- Leakage of both directions divided by the window radius controls the
distance between a genuine filtered component and a trial direction. -/
theorem isolate_error (h : H.IsHermitian) (hp : 0 < η) (hs : 2*η ≤ |μ-ν|)
    (hi : ‖op H (x+y) - (μ:ℂ) • (x+y)‖ ≤ ε)
    (ho : ‖op H (x-y) - (ν:ℂ) • (x-y)‖ ≤ ε) :
    η * ‖isolate h μ η x - (x+y)‖ ≤ 2*ε := by
  have hn := (norm_nonneg _).trans hi
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  refine le_trans ?_ (show ‖op H (x+y) - (μ:ℂ) • (x+y)‖^2 +
      ‖op H (x-y) - (ν:ℂ) • (x-y)‖^2 ≤ (2*ε)^2 by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hi 2,pow_le_pow_left₀ (norm_nonneg _) ho 2])
  rw [mul_pow,← repr_norm_sum h.eigenvectorBasis,Finset.mul_sum,energy_sum h,
    energy_sum h,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => isolate_entry h x y hp hs i)

end Qatlib.Papers.WongMultimark16.Search.Physical
