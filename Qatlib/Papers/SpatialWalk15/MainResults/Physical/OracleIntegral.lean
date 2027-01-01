/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SourceMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A time-integral constraint on every marked transition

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
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral


/-- Integral expression for the amplitude difference along an arbitrary
test vector y, with the source always evolved by the free driver. -/
theorem change_identity (hh : H.IsHermitian) (i : V)
    (s y : EuclideanSpace ℂ V) (T : ℝ) :
    ∫ r in (0:ℝ)..T, -Complex.I * ⟪ket i,walk H r s⟫_ℂ *
      ⟪y,walk (H-mark i) (T-r) (ket i)⟫_ℂ = -changeAt H i s y T := by
  let A := H-mark i
  let u := walk A (-T) y
  have ha : A.IsHermitian := hh.sub (mark_hermitian i)
  have he (r : ℝ) : ⟪y,walk A (T-r) (ket i)⟫_ℂ = ⟪walk A r u,ket i⟫_ℂ := by
    rw [backwards ha]
    unfold u
    rw [consecutive,neg_sub,sub_eq_add_neg]
  have hf : Continuous (fun r => -Complex.I * ⟪ket i,walk H r s⟫_ℂ *
      ⟪y,walk A (T-r) (ket i)⟫_ℂ) :=
    (continuous_const.mul (continuous_const.inner (trajectory H s))).mul
      (continuous_const.inner ((trajectory A (ket i)).comp (continuous_const.sub continuous_id')))
  rw [integral_eq_sub_of_hasDerivAt (f := fun r => ⟪walk A r u,walk H r s⟫_ℂ)
    (f' := fun r => -Complex.I * ⟪ket i,walk H r s⟫_ℂ * ⟪y,walk A (T-r) (ket i)⟫_ℂ)
    _ (hf.intervalIntegrable _ _)]
  · have hv : walk A T u = y := by unfold u; rw [consecutive,add_neg_cancel,start]
    rw [hv,start,start,changeAt,inner_sub_right,neg_sub,backwards ha y s]
  intro r _
  rw [he]
  exact overlap_derivative hh i s u r

/-- Integrated scalar Young inequality with a freely chosen scale.
It will be optimized at a multiple of the square-root clock. -/
theorem time_product {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (ht : 0 ≤ T) (hp : 0 ≤ p) :
    2*p * ‖∫ r in (0:ℝ)..T, -Complex.I * f r * g (T-r)‖ ≤
      p^2 * (∫ r in (0:ℝ)..T, ‖f r‖^2) + (∫ r in (0:ℝ)..T, ‖g r‖^2) := by
  have hq : Continuous (fun r => g (T-r)) := hg.comp (continuous_const.sub continuous_id')
  have hc : Continuous (fun r => 2*p * ‖-Complex.I * f r * g (T-r)‖) :=
    continuous_const.mul ((continuous_const.mul hf).mul hq).norm
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm ht)
    (by positivity)) ?_
  rw [← intervalIntegral.integral_const_mul]
  have hu : IntervalIntegrable (fun r => p^2*‖f r‖^2) volume 0 T :=
    (continuous_const.mul (hf.norm.pow 2)).intervalIntegrable 0 T
  have hv : IntervalIntegrable (fun r => ‖g (T-r)‖^2) volume 0 T :=
    (hq.norm.pow 2).intervalIntegrable 0 T
  refine (intervalIntegral.integral_mono_on ht (hc.intervalIntegrable _ _) (hu.add hv) ?_).trans_eq ?_
  · intro r _
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul]
    nlinarith [sq_nonneg (p*‖f r‖-‖g (T-r)‖)]
  rw [intervalIntegral.integral_add hu hv,intervalIntegral.integral_const_mul,
    integral_comp_sub_left (fun r => ‖g r‖^2),sub_self,sub_zero]

/-- The integrated free occupation of the marked site and the integrated
response bound the change in any observation. -/
theorem change_bound (hh : H.IsHermitian) (i : V) (s y : EuclideanSpace ℂ V)
    (ht : 0 ≤ T) (hp : 0 ≤ p) :
    2*p * ‖changeAt H i s y T‖ ≤ p^2 * occupation H s i T + response (H-mark i) i y T := by
  have hu := time_product (continuous_const.inner (trajectory H s) (g := fun r => walk H r s)
    (f := fun _ => ket i)) (continuous_const.inner (trajectory (H-mark i) (ket i))
    (f := fun _ => y)) ht hp
  rwa [change_identity hh,norm_neg] at hu

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
