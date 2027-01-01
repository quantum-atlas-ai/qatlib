/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TargetReadout
public import Qatlib.Papers.SwitchAdiab12.MainResults.SwitchProfile
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the expectation of a fixed observable in the actual evolution

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Escape

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
open scoped InnerProductSpace
variable {A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {v z : EuclideanSpace ℂ V} {q : ℝ → EuclideanSpace ℂ V} {F : ℝ → ℝ}

/-- Expectation in the evolving complex Hilbert space. -/
def value (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (v : EuclideanSpace ℂ V) :=
  (inner ℂ v (A v)).re

/-- Instantaneous contribution to the derivative of an expectation. -/
def rate (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (v z : EuclideanSpace ℂ V) :=
  2*(inner ℂ (A v) z).re

omit [DecidableEq V] in
/-- Bound the expectation on any unit vector in operator norm. -/
theorem value_bound (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (hv : ‖v‖ = 1) :
    |value A v| ≤ ‖A‖ := by
  have he := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v (A v))
  rw [hv,one_mul] at he
  exact he.trans ((A.le_opNorm v).trans_eq (by rw [hv,mul_one]))

omit [DecidableEq V] in
/-- The real derivative uses both occurrences of the state. -/
theorem observe (ha : IsSelfAdjoint A) (h : HasDerivAt q z t) :
    HasDerivAt (fun r => value A (q r)) (rate A (q t) z) t := by
  have hu : HasDerivAt (fun r => A (q r)) (A z) t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.inner ℂ h hu)
  have he : inner ℂ (A (q t)) z = inner ℂ (q t) (A z) := ha.isSymmetric _ _
  have hs : (inner ℂ z (A (q t))).re = (inner ℂ (A (q t)) z).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  change HasDerivAt (fun r => value A (q r))
    (inner ℂ (q t) (A z)+inner ℂ z (A (q t))).re t at hd
  rw [Complex.add_re,← he,hs,← two_mul] at hd
  exact hd

omit [DecidableEq V] in
/-- The real-valued derivative is additive in the observed operator. -/
theorem add_rate (A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (v z : EuclideanSpace ℂ V) :
    rate (A+B) v z = rate A v z + rate B v z := by
  rw [rate,rate,rate,_root_.add_apply,inner_add_left,Complex.add_re,mul_add]

omit [DecidableEq V] in
/-- A real scaling of an observable scales its derivative. -/
theorem scale_rate (a : ℝ) (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (v z : EuclideanSpace ℂ V) :
    rate (a • A) v z = a*rate A v z := by
  rw [rate,rate,_root_.smul_apply,← Complex.coe_smul,inner_smul_left]
  simp only [Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

omit [DecidableEq V] in
/-- At each instant, the state derivative contributes zero to the energy of its generator. -/
theorem cancels (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (v : EuclideanSpace ℂ V) (T : ℝ) : rate A v ((-Complex.I*(T:ℂ)) • A v) = 0 := by
  rw [rate,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [sq]

/-- Potential and kinetic derivatives cancel with the actual interpolation weights. -/
theorem balance (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (v : EuclideanSpace ℂ V) (s T : ℝ) :
    let z := (-Complex.I*(T:ℂ)) • operator G W s v
    (1-s)*rate (lift (G.lapMatrix ℝ)) v z + s*rate (lift (diagonal W)) v z = 0 := by
  have h : operator G W s = (1-s) • lift (G.lapMatrix ℝ)+s • lift (diagonal W) := by
    rw [operator,pathOp,lift_add,lift_scale,lift_scale]
  dsimp only
  rw [← scale_rate,← scale_rate,← add_rate,← h,cancels]

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
