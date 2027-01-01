/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.MismatchLimit

@[expose] public section

/-!
# Asymptotic order for centred product couplings

No commutation of the bath state with its Hamiltonian is needed. A
nonzero leading coefficient gives an actual lower bound at small times.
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
open Filter Topology Asymptotics
open Qatlib.Concepts.ReferenceError.RefTraceError

variable {D : ℕ}

/-- A nonzero reduced noise coefficient forces first-order mismatch. -/
theorem positive_lower {H : Operator D} {E B : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian)
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g : ℝ)
    (hn : 0 < inducedOneNorm (noise J B)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * (inducedOneNorm (noise J B) / 2) ≤
      distance B τ (limiting H E J τ) (joint H E J g) := by
  have h := (coefficient_limit hh he hj hc hb g).eventually
    (lt_mem_nhds (half_lt_self hn))
  filter_upwards [self_mem_nhdsWithin,h] with τ ht hτ
  rw [mul_comm]
  exact ((lt_div_iff₀ ht).mp hτ).le

theorem centred_order {H : Operator D} {E B : Operator 2} {J : Joint D}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hj : J.IsHermitian)
    (hc : CentredAt J B) (hb : IsDensityOperator B) (g : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), distance B τ (limiting H E J τ) (joint H E J g) ≤
      3 * τ * ‖J‖ ^ 2 := by
  by_cases hz : J = 0
  · refine Eventually.of_forall fun τ => ?_
    simp only [distance, limiting, joint, hz, smul_zero, add_zero, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact induced_le (by intros; simp)
  have hp : 0 < ‖J‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
  have h := (coefficient_limit hh he hj hc hb g).eventually
    (gt_mem_nhds (show inducedOneNorm (noise J B) < 3 * ‖J‖^2 by
      linarith only [noise_bound J hb,hp]))
  filter_upwards [self_mem_nhdsWithin,h] with τ ht hτ
  rw [mul_right_comm]
  exact ((div_lt_iff₀ ht).mp hτ).le

/-- Eq. (A19) for an arbitrary centred product interaction at fixed coupling. -/
theorem product_bigO {H S : Operator D} {E B Y : Operator 2}
    (hh : H.IsHermitian) (he : E.IsHermitian) (hs : S.IsHermitian) (hb : B.IsHermitian)
    (hc : CentredAt (S ⊗ₖ B) Y) (hy : IsDensityOperator Y) (g : ℝ) :
    (fun τ => distance Y τ (limiting H E (S ⊗ₖ B) τ) (joint H E (S ⊗ₖ B) g)) =O[𝓝[>] 0]
      (fun τ => τ * ‖B ^ 2‖ * ‖S‖ ^ 2) := by
  have hj : (S ⊗ₖ B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.kroneckerMap_conjTranspose, hs.eq, hb.eq]
  have he' := CStarRing.norm_star_mul_self (x := B)
  rw [Matrix.star_eq_conjTranspose, hb.eq, ← sq] at he'
  refine isBigO_iff.mpr ⟨3,?_⟩
  filter_upwards [self_mem_nhdsWithin,centred_order hh he hj hc hy g] with τ ht hτ
  have hn := (Matrix.traceNorm_nonneg _).trans
    (test_distance hy τ (hermitian hh he hj (Real.sqrt τ)⁻¹) (hermitian hh he hj g)
      (X := 0) (by simp))
  change 0 < τ at ht
  unfold limiting
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, he', abs_of_nonneg (by positivity)]
  rw [l2_norm_kronecker] at hτ
  exact hτ.trans (le_of_eq (by ring))

end Qatlib.Papers.RepeatedLind23.MainResults.Appendix
