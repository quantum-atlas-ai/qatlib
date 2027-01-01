/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Norm control for a family of weighted Fourier differences

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath.BornBridge

/-- The kinetic term alone drives the test vector. -/
def diffVelocity (w : V n d) (γ : ℝ → ℝ) (f : V n d → ℝ) (t : ℝ) :=
  (Complex.I * (γ t:ℂ)) • weighted (fun m => f m * energy m) (aligned w (searchState w γ t))

/-- A simultaneous derivative in the Euclidean norm on all momenta. -/
theorem diffVelocity_deriv (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    (f : V n d → ℝ) (t : ℝ) :
    HasDerivAt (fun u =>
      toEuclidean_fromVec (weighted f (difference w (searchState w γ u))))
        (toEuclidean_fromVec (diffVelocity w γ f t)) t := by
  apply euclidean_deriv
  apply hasDerivAt_pi.mpr
  intro m
  have hu := (difference_deriv w h t m).const_mul (f m:ℂ)
  simp only [diffVelocity,Pi.smul_apply,smul_eq_mul,weighted,Complex.ofReal_mul]
  convert hu using 1
  simp only [Complex.ofReal_mul]
  ring

/-- Uniform velocity bound in terms of the maximum of |f| times
the kinetic energy symbol. -/
theorem diffVelocity_norm (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {f : V n d → ℝ} {t E R : ℝ} (he : 0 ≤ E) (hf : ∀ m, |f m * energy m| ≤ E)
    (hr : |γ t| ≤ R) : ‖toEuclidean_fromVec (diffVelocity w γ f t)‖ ≤ R*E := by
  rw [diffVelocity,state_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul hr (weighted_bound w hf he (searchState_normalized w h t))
    (norm_nonneg _) ((abs_nonneg _).trans hr)

/-- Displacement estimate on an arbitrary interval of bounded rates.
No assumption of monotonicity or adiabatic following enters here. -/
theorem difference_move (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {f : V n d → ℝ} {a t E R : ℝ} (he : 0 ≤ E) (hf : ∀ m, |f m * energy m| ≤ E)
    (ha : a ≤ t) (hr : ∀ u ∈ Set.Icc a t, |γ u| ≤ R) :
    ‖toEuclidean_fromVec (weighted f (difference w (searchState w γ a)) -
      weighted f (difference w (searchState w γ t)))‖ ≤ R*E*(t-a) := by
  have hx := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => toEuclidean_fromVec (weighted f (difference w (searchState w γ u))))
    (f':=fun u => toEuclidean_fromVec (diffVelocity w γ f u))
    (C:=R*E) (fun u _ => (diffVelocity_deriv w h f u).hasDerivWithinAt)
    (fun u hu => diffVelocity_norm w h he hf (hr u hu)) (convex_Icc a t)
    (Set.right_mem_Icc.mpr ha) (Set.left_mem_Icc.mpr ha)
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ha)] at hx
  exact hx

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
