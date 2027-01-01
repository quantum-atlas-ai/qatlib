/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.DysonEvolution
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.Star.Unitary

@[expose] public section

/-!
# Unitarity along the entire time axis

The propagator of [ElgartHagedorn2012SwitchAdiab, (II.7)] acts on a
possibly infinite-dimensional space. We differentiate U*U. The other
identity follows by continuity of the idempotent 1−UU* and the gap
between norm zero and norm one for idempotents.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Dyson

open Set

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  [StarRing B] [StarModule ℝ B] [ContinuousStar B] {J : ℝ → B}

private theorem continuous_idempotent {A : Type*} [NormedRing A]
    (P : ℝ → A) (hp : Continuous P) (h0 : P 0 = 0) (hid : ∀ s, P s * P s = P s)
    (s : ℝ) : P s = 0 := by
  have hn (t : ℝ) : ‖P t‖ ≤ ‖P t‖ * ‖P t‖ :=
    (congrArg norm (hid t).symm).le.trans (norm_mul_le _ _)
  by_contra h
  have ht := norm_pos_iff.mpr h
  have hl : 1 / 2 ≤ ‖P s‖ := by nlinarith [hn s]
  obtain ⟨u, hu⟩ := intermediate_value_univ 0 s hp.norm
    (show (1 / 2 : ℝ) ∈ Icc ‖P 0‖ ‖P s‖ from ⟨by rw [h0]; norm_num, hl⟩)
  change ‖P u‖ = 1 / 2 at hu
  have hm := hn u
  rw [hu] at hm
  norm_num at hm

/-- For a continuous skew-adjoint generator, the adjoint evolution has the
opposite generator acting on the right. -/
theorem adjoint_derivative (hJ : Continuous J) (hstar : ∀ s, star (J s) = -J s) (t : ℝ) :
    HasDerivAt (fun s => star (evolution J s)) (-(star (evolution J t) * J t)) t := by
  simpa only [star_mul, hstar, mul_neg] using (derivative hJ t).star

/-- The ordered solution of a continuous skew-adjoint generator is unitary
at all real times. This proves both inverse identities without finite dimensionality. -/
theorem mem_unitary (hJ : Continuous J) (hstar : ∀ s, star (J s) = -J s) (t : ℝ) :
    evolution J t ∈ unitary B := by
  let U := evolution J
  have hd (s : ℝ) : HasDerivAt (fun r => star (U r) * U r) 0 s := by
    have hs := (adjoint_derivative hJ hstar s).fun_mul (derivative hJ s)
    rw [neg_mul, mul_assoc, neg_add_cancel] at hs
    exact hs
  have hl (s : ℝ) : star (U s) * U s = 1 := by
    have hn := is_const_of_deriv_eq_zero
      (show Differentiable ℝ (fun r => star (U r) * U r) from fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) s 0
    simpa only [U, at_zero hJ, star_one, mul_one] using hn
  have hu : Continuous U := continuous_iff_continuousAt.mpr fun s => (derivative hJ s).continuousAt
  let P := fun s => (1 : B) - U s * star (U s)
  have hp : Continuous P := continuous_const.sub (hu.mul hu.star)
  have h0 : P 0 = 0 := by simp [P, U, at_zero hJ]
  have hid (s : ℝ) : P s * P s = P s := by
    have he : U s * star (U s) * (U s * star (U s)) = U s * star (U s) := by
      rw [← mul_assoc, mul_assoc (U s) (star (U s)) (U s), hl, mul_one]
    dsimp only [P]
    rw [sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
  exact ⟨hl t, (sub_eq_zero.mp (continuous_idempotent P hp h0 hid t)).symm⟩

end Qatlib.Papers.SwitchAdiab12.MainResults.Dyson
