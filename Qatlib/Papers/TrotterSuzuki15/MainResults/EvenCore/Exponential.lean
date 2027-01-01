/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Weak
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact isometry groups for bounded skew approximants
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]


variable {A : V →L[ℂ] V}

/-- The exponential of a bounded generator at a signed real
time acts by a continuous complex-linear endomorphism. -/
def motion (A : V →L[ℂ] V) (t : ℝ) : V →L[ℂ] V := NormedSpace.exp (t • A)

/-- The time-zero action is the identity. -/
theorem motion_zero (A : V →L[ℂ] V) (v : V) : motion A 0 v = v := by
  rw [motion,zero_smul,NormedSpace.exp_zero,one_apply_eq_self]

/-- The ordinary group identity follows from commutation of
all the real multiples of one operator. -/
theorem motion_add (A : V →L[ℂ] V) (s t : ℝ) (v : V) :
    motion A (s+t) v = motion A s (motion A t v) := by
  let : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℂ _
  unfold motion
  rw [add_smul,NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t),
    mul_apply_eq_comp]

/-- Strong derivative of the evaluated operator exponential. -/
theorem motion_velocity (A : V →L[ℂ] V) (v : V) (t : ℝ) :
    HasDerivAt (fun s => motion A s v) (A (motion A t v)) t := by
  let L := (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_exp_smul_const' A t)

/-- The flow of a bounded skew operator preserves the inner
product, by differentiating the pairing on any two inputs. -/
theorem motion_inner (h : Skew A.toLinearMap) (v w : V) (t : ℝ) :
    inner ℂ (motion A t v) (motion A t w) = inner ℂ v w := by
  let f := fun t => inner ℂ (motion A t v) (motion A t w)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hh := (motion_velocity A v s).inner ℂ (motion_velocity A w s)
    have hz : inner ℂ (motion A s v) (A (motion A s w)) =
        -inner ℂ (A (motion A s v)) (motion A s w) := h _ _
    rwa [hz,neg_add_cancel] at hh
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [f,motion_zero] using hh

/-- The bounded approximation is realized by an actual
surjective isometry at every real time. -/
def gate (h : Skew A.toLinearMap) (t : ℝ) : Gate V where
  toFun := motion A t
  invFun := motion A (-t)
  left_inv v := by rw [← motion_add,neg_add_cancel,motion_zero]
  right_inv v := by rw [← motion_add,add_neg_cancel,motion_zero]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' v := by
    have hh := congrArg (RCLike.re (K := ℂ)) (motion_inner h v v t)
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

/-- A bounded skew generator gives the full group structure
used by the domain evolution calculus. -/
def boundedFlow (h : Skew A.toLinearMap) : Flow V where
  gen := A.toLinearMap
  act := gate h
  zero := motion_zero A
  add := motion_add A
  origin v := by
    have hd := motion_velocity A v 0
    rw [motion_zero] at hd
    exact hd

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
