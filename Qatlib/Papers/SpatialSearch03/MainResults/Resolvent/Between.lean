/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Simple
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BothSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Excluding a zero level and locating the first positive root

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

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state)

variable {γ a b : ℝ}

/-- The eigenvalues of the marked walk avoid zero for positive coupling,
even in dimensions where other Fourier energies are degenerate. -/
theorem level_ne_zero (hg : 0 < γ) (w i : V n d) : level γ w i ≠ 0 := by
  intro he
  have hw : state γ w i w = 0 := by rw [state_marked,he];simp
  let c := Inner (mode 0) (state γ w i)
  have h : state γ w i = c • mode (0 : V n d) := by
    apply modes_ext
    intro m
    rw [inner_smul_state,mode_orthogonal]
    by_cases hm : m = 0
    · simp [hm,c]
    · have h1 := state_mode γ w i m
      rw [hw,zero_mul,he,sub_zero] at h1
      have hn := Complex.ofReal_ne_zero.mpr (mul_pos hg (energy_pos hm)).ne'
      rw [ite_eq_right hm,mul_zero]
      exact (mul_eq_zero.mp h1).resolve_left hn
  have hz := congrFun h w
  rw [hw, Pi.smul_apply,smul_eq_mul] at hz
  have hp : mode (0 : V n d) w ≠ 0 := by
    rw [← norm_pos_iff,mode_norm]
    exact inv_pos.mpr (scale_pos _ _)
  have h0 := (mul_eq_zero.mp hz.symm).resolve_right hp
  rw [h0,zero_smul] at h
  have h1 := state_normalized γ w i
  rw [h,normalized_iff_inner_self] at h1
  simp [Qatlib.Foundations.PureStateMath.Inner] at h1

/-- The secular function increases strictly between zero and the
smallest nonzero unmarked energy. -/
theorem initial_interval (ha : 0 < a) (hab : a < b)
    (hb : ∀ m ∈ rest n d, b < γ * energy m) :
    secular γ n d a < secular γ n d b := by
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (volume_pos n d))
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro m _
  change (γ * energy m - a)⁻¹ < (γ * energy m - b)⁻¹
  by_cases hm : m = 0
  · rw [hm,energy_zero,mul_zero,zero_sub,zero_sub,inv_neg,inv_neg,neg_lt_neg_iff]
    exact inv_strictAnti₀ ha hab
  · exact inv_strictAnti₀ (sub_pos.mpr (hb m (mem_erase.mpr ⟨hm,mem_univ _⟩)))
      (sub_lt_sub_left hab _)

/-- Every positive energy is at least the root lying below the first pole. -/
theorem first_positive (w : V n d) (hb : ∀ m ∈ rest n d, b < γ * energy m)
    (hf : secular γ n d b = 1) (i : V n d) (hi : 0 < level γ w i) :
    b ≤ level γ w i := by
  by_contra! h
  have hp : ∀ m : V n d, γ * energy m ≠ level γ w i := by
    intro m
    by_cases hm : m = 0
    · rw [hm,energy_zero,mul_zero]
      exact hi.ne
    exact (h.trans (hb m (mem_erase.mpr ⟨hm,mem_univ _⟩))).ne'
  have he := initial_interval hi h hb
  rw [level_root γ w i hp,hf] at he
  exact lt_irrefl _ he

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
