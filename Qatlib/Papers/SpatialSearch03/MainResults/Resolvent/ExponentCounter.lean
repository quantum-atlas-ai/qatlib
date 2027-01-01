/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ExponentTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# No uniform estimate with the exponent printed in (78)

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

theorem test_scale_exceeds {k K g a B : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hg : g ≤ 8*k) (ha : 0 ≤ a) (_hb : 0 < B) (ht : 8*K*B^2 < k)
    (h : 1 ≤ K*g*a^2) : B < a*k := by
  by_contra! he
  have hl := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg hK) (sq_nonneg _))
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg k)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg ha hk.le) he 2) (show 0 ≤ 8*K*k by positivity)
  linarith [mul_lt_mul_of_pos_right ht hk]

/-- The critical-window success estimate supplies witnesses at arbitrarily
large side lengths for any proposed uniform constant. -/
theorem test_signal_large {B : ℝ} (hb : 0 < B) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ [NeZero (k^2)], 4 ≤ k ∧
      ∃ t : ℝ, 0 < t ∧ ∀ w : V (k^2) 4,
        B < ‖signal (testRate k) w t‖ * k := by
  let K := loss (windowCost 4 1) ^ 2 * bound 4 ^ 3
  have hK : 0 ≤ K := by
    have hp := zero_lt_one.trans_le (bound_ge 4)
    unfold K
    positivity
  obtain ⟨N,hN⟩ := four_window 1 zero_le_one
  obtain ⟨M,hM⟩ := exists_nat_gt (8*K*B^2)
  refine ⟨max 4 (max M N),?_⟩
  intro k hk inst
  have h4 : 4 ≤ k := by omega
  have hn : N ≤ k^2 := by nlinarith [show N ≤ k by omega]
  obtain ⟨t,ht,_,_,hs,_⟩ := hN (k^2) hn (testRate k) (test_window h4)
  have hu := hM.trans_le (Nat.cast_le.mpr (show M ≤ k by omega))
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact ⟨h4,t,ht,fun w => test_scale_exceeds hp hK (test_log h4).2 (norm_nonneg _)
    hb hu (hs w)⟩

/-- At ε = 1/3, no c' independent of the detuning and size can give (78)
uniformly below the critical point. This counterexample approaches the
critical point and makes no claim against a fixed-distance estimate. -/
theorem printed_exponent_false {c : ℝ} (hc : 0 < c) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ [NeZero (k^2)],
      0 < testRate k ∧ testRate k < continuum 4 ∧
      ∃ t : ℝ, 0 < t ∧ ∀ w : V (k^2) 4,
        2 / (Real.sqrt (((k^2:ℕ):ℝ)^4) * c * testRate k *
          (continuum 4 - testRate k) ^ ((1:ℝ)/(1+1/3))) < ‖signal (testRate k) w t‖ := by
  obtain ⟨N,hN⟩ := test_signal_large (show 0 < 128/c by positivity)
  refine ⟨N,?_⟩
  intro k hk inst
  obtain ⟨h4,t,ht,hh⟩ := hN k hk
  obtain ⟨hl,hr⟩ := testRate_bounds h4
  have hp : 0 < testRate k := by linarith
  have hu : 0 < k := by omega
  refine ⟨hp,hr,t,ht,?_⟩
  intro w
  rw [show Real.sqrt (((k^2:ℕ):ℝ)^4) * c * testRate k *
      (continuum 4 - testRate k) ^ ((1:ℝ)/(1+1/3)) =
      Real.sqrt (((k^2:ℕ):ℝ)^4) * (continuum 4 - testRate k) ^ ((1:ℝ)/(1+1/3)) *
        c * testRate k by ring,test_denominator hu,div_lt_iff₀ (by positivity)]
  have he := (div_lt_iff₀ hc).mp (hh w)
  linarith [mul_lt_mul_of_pos_right he hp]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
