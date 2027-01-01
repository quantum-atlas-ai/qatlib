/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FirstPair
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Cancellation of the entire spectral tail above the first excited state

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


variable {γ x y ε : ℝ} {w i j : V n d}

/-- Removing two chosen states leaves an error bounded by the signed
sum of their weights when all remaining levels are nonnegative. -/
theorem tail_bound (h : i ≠ j)
    (hp : ∀ l, l ≠ i → l ≠ j → 0 ≤ level γ w l) (t : ℝ) :
    ‖signal γ w t - (phase (level γ w i) t * (weight γ w i : ℂ) +
      phase (level γ w j) t * (weight γ w j : ℂ))‖ ≤ weight γ w i + weight γ w j := by
  classical
  let s := (univ.erase i).erase j
  let f := fun l => phase (level γ w l) t * (weight γ w l : ℂ)
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have he : signal γ w t = f i + (f j + ∑ l ∈ s, f l) := by
    rw [signal_sum,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ hj]
  have hv : ∑ l ∈ s, weight γ w l =
      (Real.sqrt ((n:ℝ)^d))⁻¹ - (weight γ w i + weight γ w j) := by
    have hw := weight_sum γ w
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ hj] at hw
    unfold s
    linarith
  have hn : ∀ l ∈ s, ‖f l‖ = -weight γ w l := by
    intro l hl
    obtain ⟨hlj,hli⟩ := mem_erase.mp hl
    have hh := hp l (mem_erase.mp hli).1 hlj
    have hu : weight γ w l ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sqrt_nonneg _)) hh) (mass_nonneg _ _ _)
    unfold f
    rw [norm_mul,phase_norm,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos hu]
  change ‖signal γ w t - (f i + f j)‖ ≤ _
  rw [he,← add_assoc,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_congr rfl hn,sum_neg_distrib,hv]
  linarith [inv_pos.mpr (scale_pos n d)]

/-- Leading coefficient for the physical transition amplitude. -/
def amplitudeScale (n d : ℕ) [NeZero n] (γ : ℝ) :=
  Real.sqrt ((n:ℝ)^d) * γ / width n d

/-- This scale is positive throughout the two-root regime. -/
theorem Fine.amplitude_pos (a : Fine n d γ ε) : 0 < amplitudeScale n d γ :=
  div_pos (mul_pos (scale_pos n d) a.rate) a.scale

/-- Ratio identity for either of the two signed weights. -/
theorem Fine.weight_identity (a : Fine n d γ ε) (he : level γ w i = γ*x) :
    weight γ w i = -(x * width n d * mass γ w i) * amplitudeScale n d γ := by
  rw [weight,he,amplitudeScale]
  have hw := a.scale
  field_simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
