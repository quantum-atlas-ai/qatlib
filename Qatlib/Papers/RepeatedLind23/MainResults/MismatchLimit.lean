/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.MismatchLeading
public import Qatlib.Papers.RepeatedLind23.MainResults.AppendixOrder

@[expose] public section

/-!
# The coefficient of the error in Eq. (A19)

For a fixed ordinary coupling, the limit is the induced norm of the
reduced interaction noise. The coefficient can vanish.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Appendix

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Centred
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Filter Topology
open Qatlib.Concepts.ReferenceError.RefTraceError

variable {D : ℕ}

theorem noise_bound (J : Joint D) {B : Operator 2} (hb : IsDensityOperator B) :
    inducedOneNorm (noise J B) ≤ 2 * ‖J‖ ^ 2 := by
  refine induced_le ?_
  intro X hx
  exact (noise_le J X hb).trans (mul_le_of_le_one_right (by positivity) hx)

theorem leading_distance {H : Operator D} {E B : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian)
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g : ℝ)
    {τ : ℝ} (ht : 0 < τ) (hs : τ ≤ 1) :
    |distance B τ (limiting H E J τ) (joint H E J g) / τ -
      inducedOneNorm (noise J B)| ≤ Real.sqrt τ * driftCost H E J g := by
  let A := limiting H E J τ
  let C := joint H E J g
  let f := fun X => riStepFromHamiltonian A B τ X - riStepFromHamiltonian C B τ X
  have hnorm (X : Operator D) :
      ((τ : ℂ) • noise J B X).traceNorm = τ * (noise J B X).traceNorm := by
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ ht]
    suffices h : inducedOneNorm (noise J B) ≤
        (distance B τ A C + τ * Real.sqrt τ * driftCost H E J g) / τ by
      change _ ≤ distance B τ A C
      linarith only [(le_div_iff₀ ht).mp h]
    refine induced_le ?_
    intro X hx
    rw [le_div_iff₀ ht, mul_comm, ← hnorm]
    have h := Matrix.traceNorm_add_le (f X) (-(f X - (τ : ℂ) • noise J B X))
    rw [show f X + -(f X - (τ : ℂ) • noise J B X) = (τ : ℂ) • noise J B X by abel,
      Matrix.traceNorm_neg] at h
    exact h.trans (add_le_add (test_distance hb τ (hermitian hh he hj _) (hermitian hh he hj _) hx)
      (leading_map hh he hj hc hb g ht hs hx))
  · rw [sub_le_iff_le_add, div_le_iff₀ ht]
    refine induced_le ?_
    intro X hx
    have h := Matrix.traceNorm_add_le (f X - (τ : ℂ) • noise J B X) ((τ : ℂ) • noise J B X)
    rw [sub_add_cancel, hnorm] at h
    have hX : (noise J B X).traceNorm ≤ inducedOneNorm (noise J B) :=
      le_induced (c := 2 * ‖J‖^2) (fun Y hy =>
        (noise_le J Y hb).trans (mul_le_of_le_one_right (by positivity) hy)) hx
    refine h.trans ((add_le_add (leading_map hh he hj hc hb g ht hs hx)
      (mul_le_mul_of_nonneg_left hX ht.le)).trans ?_)
    exact le_of_eq (by ring)

theorem coefficient_limit {H : Operator D} {E B : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian)
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g : ℝ) :
    Tendsto (fun τ => distance B τ (limiting H E J τ) (joint H E J g) / τ)
      (𝓝[>] 0) (𝓝 (inducedOneNorm (noise J B))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (g := fun τ => Real.sqrt τ * driftCost H E J g) ?_
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with τ ht hs
    rw [Real.norm_eq_abs]
    exact leading_distance hh he hj hc hb g ht (le_of_lt hs)
  · simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const
      (driftCost H E J g)

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
