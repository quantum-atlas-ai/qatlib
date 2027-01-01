/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Visible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Strictness at a root and the domain of the slope estimate following (70)

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ E : ℝ}

/-- At least two unperturbed energies are distinct on any nontrivial lattice,
so not all reciprocal differences can be one. -/
theorem reciprocal_varies (hn : 1 < n) (hd : 0 < d) (hg : 0 < γ) (E : ℝ) :
    ∃ m : V n d, (γ * energy m - E)⁻¹ ≠ 1 := by
  by_contra! h
  obtain ⟨m,hm⟩ := rest_nonempty hn hd
  have h0 := h 0
  have h1 := h m
  rw [inv_eq_one] at h0 h1
  rw [energy_zero] at h0
  linarith [mul_pos hg (rest_pos hm)]

/-- On a nontrivial lattice every non-pole secular root satisfies F′(E) > 1.
The excess over one is the mean squared deviation of the reciprocal gaps. -/
theorem root_derivative_strict (hn : 1 < n) (hd : 0 < d) (hg : 0 < γ)
    (hp : ∀ m : V n d, γ * energy m ≠ E) (hf : secular γ n d E = 1) :
    1 < deriv (secular γ n d) E := by
  let f := fun m : V n d => (γ*energy m - E)⁻¹
  have hv := volume_pos n d
  have hh : ∑ m, f m = (n:ℝ)^d := by
    rw [secular,← div_eq_inv_mul,div_eq_iff hv.ne',one_mul] at hf
    exact hf
  obtain ⟨m,hm⟩ := reciprocal_varies hn hd hg E
  have hs : 0 < ∑ u, (f u - 1)^2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨m,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hm)⟩
  have h1 : ∑ u, (f u - 1)^2 = (∑ u, f u ^ 2) - (n:ℝ)^d := by
    simp_rw [show ∀ u, (f u - 1)^2 = f u ^ 2 - 2*f u + 1 from fun _ => by ring,
      sum_add_distrib,sum_sub_distrib,← mul_sum,hh,sum_const,card_univ,volume,
      nsmul_eq_mul,Nat.cast_pow,mul_one]
    ring
  rw [h1] at hs
  rw [(slope_derivative hp).deriv,slope,← div_eq_inv_mul,lt_div_iff₀ hv,one_mul]
  exact sub_pos.mp hs

/-- Taken at all negative energies, the slope claim would be false.
Even at a positive coupling, E = −2 is off every pole and F′(−2) ≤ 1/4. -/
theorem derivative_at_neg_two (n d : ℕ) [NeZero n] (hg : 0 < γ) :
    0 < deriv (secular γ n d) (-2) ∧ deriv (secular γ n d) (-2) ≤ 1/4 := by
  have hp : ∀ m : V n d, γ * energy m ≠ -2 := by
    intro m
    linarith [mul_nonneg hg.le (energy_nonneg m)]
  refine ⟨derivative_positive hp,?_⟩
  have hv := volume_pos n d
  have h (m : V n d) : (γ * energy m - -2)⁻¹ ^ 2 ≤ (1:ℝ)/4 := by
    have he : 2 ≤ γ * energy m - -2 := by linarith [mul_nonneg hg.le (energy_nonneg m)]
    have hh := inv_anti₀ (by norm_num : (0:ℝ) < 2) he
    have hs := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hh 2
    norm_num at hs
    simpa only [sub_neg_eq_add,inv_pow] using hs
  rw [(slope_derivative hp).deriv,slope,← div_eq_inv_mul,div_le_iff₀ hv]
  refine (sum_le_sum (s:=univ) fun m _ => h m).trans_eq ?_
  rw [sum_const,card_univ,volume,nsmul_eq_mul,Nat.cast_pow,mul_comm]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
