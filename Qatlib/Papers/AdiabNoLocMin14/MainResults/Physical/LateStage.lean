/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Observable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A monotone energy on the positive part of the switch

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

/-- The derivative of the inverse kinetic coefficient is nonpositive. -/
theorem relative_speed (ht : 0 < profile t) :
    ∃ r, HasDerivAt (fun u => 1/profile u-1) r t ∧ r ≤ 0 := by
  have h := ((hasDerivAt_const t (1:ℝ)).div (profile_derivative t) ht.ne').sub_const 1
  exact ⟨_,h,by
    rw [zero_mul,zero_sub,one_mul]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg beta_pos.le (expNegInvGlue.nonneg _))) (sq_nonneg _)⟩

/-- The factor of the energy divided by the profile that remains after subtracting
a scalar kinetic upper bound. -/
def barrier (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (T t : ℝ) :=
  let u := evolution G W profile T t
  value (lift (diagonal W)) u +
    (1/profile t-1)*(value (lift (G.lapMatrix ℝ)) u-2*G.maxDegree)

/-- Only the change of the profile itself contributes to the derivative of the barrier.
The two state derivatives cancel by the physical equation. -/
theorem barrier_derivative [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (T : ℝ) (ht : 0 < profile t) :
    ∃ r, HasDerivAt (barrier G W T) r t ∧ 0 ≤ r := by
  obtain ⟨r,hr,hr'⟩ := relative_speed ht
  let u := evolution G W profile T t
  let v := (-Complex.I*(T:ℂ)) • operator G W (profile t) u
  let L := lift (G.lapMatrix ℝ)
  let D := lift (diagonal W)
  have hc := profile_properties.1.continuous
  have hv : HasDerivAt (evolution G W profile T) v t := derivative G W hc T t
  have hd := observe (lift_self (diagonal_real W)) hv
  have hl := observe (lift_self (kinetic_real G)) hv
  have hb : (1-profile t)*rate L u v+profile t*rate D u v = 0 := balance G W u _ T
  have hz : rate D u v+(1/profile t-1)*rate L u v = 0 := by
    apply mul_left_cancel₀ ht.ne'
    rw [mul_zero,mul_add,← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ ht.ne']
    linarith only [hb]
  have hm : value L u ≤ 2*G.maxDegree :=
    (le_abs_self _).trans ((value_bound L (unit G W hc T t)).trans (kinetic_norm G))
  refine ⟨_,hd.add (hr.mul (hl.sub_const (2*(G.maxDegree:ℝ)))),?_⟩
  change 0 ≤ rate D u v + (r*(value L u-2*G.maxDegree) + (1/profile t-1)*rate L u v)
  linarith only [hz,mul_nonneg_of_nonpos_of_nonpos hr' (sub_nonpos.mpr hm)]

/-- A fixed-time lower bound in terms of the potential alone. -/
theorem start_barrier [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (T : ℝ) (ht : 0 < profile t) (ht' : profile t ≤ 1) :
    value (lift (diagonal W)) (evolution G W profile T t) - 4*G.maxDegree/profile t ≤
      barrier G W T t := by
  let u := evolution G W profile T t
  let L := lift (G.lapMatrix ℝ)
  have he : |value L u| ≤ 2*G.maxDegree :=
    (value_bound L (unit G W profile_properties.1.continuous T t)).trans (kinetic_norm G)
  have hh : 0 ≤ 1/profile t-1 := sub_nonneg.mpr ((le_div_iff₀ ht).mpr (by simpa using ht'))
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hh
  change value (lift (diagonal W)) u - 4*G.maxDegree/profile t ≤
    value (lift (diagonal W)) u+(1/profile t-1)*(value L u-2*G.maxDegree)
  rw [div_eq_mul_inv (4*(G.maxDegree:ℝ)),one_div]
  rw [one_div] at hl
  linarith [Nat.cast_nonneg (α := ℝ) G.maxDegree]

/-- At t = 1 this modified energy is just the final problem expectation. -/
theorem end_barrier (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (T : ℝ) :
    barrier G W T 1 = value (lift (diagonal W)) (evolution G W profile T 1) := by
  simp [barrier,profile_properties.2.2.2.1]

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
