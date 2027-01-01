/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushCenteredGrid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A global finite-spin error estimate allowing every occupation

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}

/-- Absolute order of the finite correction, uniform even on the two
boundary sites, with a fixed polynomial weight. -/
theorem spin_error (hn : 1 ≤ n) (hi : i ≤ n) :
    Hermite.error n i*N n ≤ 256*(1+Hermite.node n i^4) := by
  rcases le_total |Hermite.node n i| (Hermite.radius n/4) with h|h
  · rw [Hermite.midpoint,abs_mul,abs_of_pos (radius_pos _),div_eq_mul_one_div] at h
    obtain ⟨hl,hr⟩ := abs_le.mp (le_of_mul_le_mul_left h (radius_pos n))
    have hp : 1/4 ≤ Critical.span (pos n i) :=
      buffer (by norm_num) ⟨by linarith only [hr],by linarith only [hl]⟩
    have hu : 2/Critical.span (pos n i)^3 ≤ 128 := by
      rw [div_le_iff₀ (pow_pos (span_pos (pos_range hi)) _)]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hp 3]
    linarith only [error_bound hn hi,hu,show 0 ≤ Hermite.node n i^4 by positivity]
  have he : Hermite.error n i ≤ N n := by
    rw [error_eq hi]
    linarith only [show 0 ≤ prevEdge n i from sqrt_nonneg _,
      show 0 ≤ Coherent.edge n i from sqrt_nonneg _,sq_nonneg (Hermite.node n i)]
  have hh := pow_le_pow_left₀ (by have := radius_pos n;positivity) h 4
  rw [div_pow,show (4:ℕ) = 2*2 from rfl,pow_mul,radius_sq] at hh
  have ht : |Hermite.node n i|^4 = Hermite.node n i^4 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_abs,pow_mul]
  linarith only [mul_le_mul_of_nonneg_right he (size_pos n).le,hh,ht]

/-- Untilted spin position controlled by the translated coordinate. -/
theorem node_weight (n i : ℕ) : |Hermite.node n i| ≤ 5*weightAt (site n i) := by
  have hh : width* |Hermite.node n i| ≤ |site n i|+1 := by
    rw [← abs_of_pos width_pos,← abs_mul,← Hermite.location]
    have he : Hermite.location n width i = site n i-pivot := (add_sub_cancel_right _ _).symm
    rw [he]
    exact (abs_sub _ _).trans (add_le_add le_rfl (by norm_num [pivot]))
  unfold width at hh
  unfold weightAt
  linarith only [hh,abs_nonneg (site n i)]

/-- The scaled finite correction is bounded by a fourth moment of actual position. -/
theorem spin_error_weight (hn : 1 ≤ n) (hi : i ≤ n) :
    Hermite.error n i*N n ≤ 160256*weightAt (site n i)^4 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) (node_weight n i) 4
  rw [mul_pow,show |Hermite.node n i|^4 = Hermite.node n i^4 by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_abs,pow_mul]] at ht
  linarith only [spin_error hn hi,ht,one_le_pow₀ (weight_ge (site n i)) (n := 4)]

/-- On a matched site the exact finite potential differs from its limiting
quartic by a fourth-order polynomially weighted error. -/
theorem finite_field :
    Spread 4 (fun n i => Hermite.error (long n) (anchor n+i)) := by
  have ht := (const_spread 1).add (node_bound.pow 4)
  refine ((ht.left 256).mul long_rate.spread).le ?_
  filter_upwards [aligned_fits] with n hn i hi
  have hj : anchor n+i ≤ long n := by omega
  rw [abs_of_nonneg (error_nonneg (long_pos n) hj)]
  refine le_trans ?_ (le_abs_self _)
  rw [← div_eq_mul_one_div,le_div_iff₀ (size_pos _)]
  exact spin_error (long_pos _) hj

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
