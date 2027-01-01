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
# The exact spectral expansion and the sum rule in (31)–(32)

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


variable (γ : ℝ) (w : V n d)

/-- Eigenbasis indices whose energies avoid the poles. -/
def visibleLevels := univ.filter fun i => ∀ m : V n d, γ * energy m ≠ level γ w i

/-- Reciprocal signed secular coefficient for the energy indexed by i. -/
def signedReciprocal (i : V n d) :=
  (level γ w i * deriv (secular γ n d) (level γ w i))⁻¹

/-- A level contributes to the spectral expansion precisely when its
marked-site coordinate is nonzero. -/
theorem visible_iff (i : V n d) : i ∈ visibleLevels γ w ↔ state γ w i w ≠ 0 := by
  rw [visibleLevels,mem_filter,and_iff_right (mem_univ _)]
  refine ⟨fun h => state_site_ne γ w i h,?_⟩
  intro h m hm
  exact h (dark_level hm).1

/-- The scalar coefficient, extended by zero on the dark eigenspaces. -/
theorem coefficient_filter (i : V n d) :
    weight γ w i =
      if i ∈ visibleLevels γ w then
        -(Real.sqrt ((n:ℝ)^d))⁻¹ * signedReciprocal γ w i else 0 := by
  split
  · next h => exact visible_weight (mem_filter.mp h).2
  · next h =>
      rw [visibleLevels,mem_filter,and_iff_right (mem_univ _)] at h
      push Not at h
      obtain ⟨m,hm⟩ := h
      exact (dark_level hm).2

/-- The spectral sum of the real-time amplitude uses only the actual simple
roots of the secular equation, with all signs and normalizations. -/
theorem secular_signal (t : ℝ) :
    signal γ w t = (-(Real.sqrt ((n:ℝ)^d))⁻¹ : ℝ) *
      ∑ i ∈ visibleLevels γ w, phase (level γ w i) t * (signedReciprocal γ w i : ℂ) := by
  rw [signal_sum,mul_sum,← sum_subset (subset_univ (visibleLevels γ w))
    (f:=fun i => phase (level γ w i) t * (weight γ w i : ℂ)) ?_]
  · apply sum_congr rfl
    intro i hi
    rw [coefficient_filter,ite_eq_left hi,Complex.ofReal_mul]
    ring
  · intro i _ hi
    rw [coefficient_filter,ite_eq_right hi,Complex.ofReal_zero,mul_zero]

/-- At zero time the visible signed reciprocal weights sum to −1,
including when the unperturbed eigenvalues have multiplicities. -/
theorem secular_sum_rule : ∑ i ∈ visibleLevels γ w, signedReciprocal γ w i = -1 := by
  have hs := weight_sum γ w
  simp_rw [coefficient_filter] at hs
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum] at hs
  apply mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (scale_pos n d).ne'))
  rw [hs]
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
