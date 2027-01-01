/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMinimize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform inverse-size error for every physical minimizing time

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
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- The optimizing quadratic parameter differs from its limiting value by
at most one further power of the inverse cube root. -/
theorem parameter_error (h : ∀ᶠ n in atTop, optimal n (S n)) : Rate 1 (deviationAt S) := by
  obtain ⟨C,hC,hc⟩ := (minimizing_lower h).trans minimum_upper
  apply rate_of_square
  refine ⟨C/0.003,by positivity,?_⟩
  filter_upwards [hc] with n hn
  change |deviationAt S n^2| ≤ C/0.003*Oscillator.mesh n
  rw [abs_of_nonneg (sq_nonneg (deviationAt S n)),div_mul_eq_mul_div,
    le_div_iff₀ (by norm_num : (0:ℝ) < 0.003)]
  linarith only [hn]

/-- Undo both changes of time coordinate. -/
theorem time_error (h : ∀ᶠ n in atTop, optimal n (S n)) :
    Rate 3 (fun n => S n-windowAt n best) := by
  have hs := second_neg.ne
  refine (((parameter_error h).right secondPower⁻¹).mul (power_rate 2)).congr ?_
  filter_upwards with n
  rw [deviationAt,parameter,target,← mul_sub,mul_comm (secondPower*_),
    inv_mul_cancel_left₀ hs,detune,Oscillator.offset,windowAt,Oscillator.mesh,sub_mul,
    div_mul_cancel₀ _ (sq_pos_of_pos (core_pos n)).ne']
  ring

/-- A nearly farthest optimizer can be selected without any uniqueness
assumption on the finite-size problem. -/
theorem almost_farthest (n : ℕ) :
    ∃ s, optimal n s ∧ ∀ t, optimal n t →
      |t-windowAt n best| ≤ |s-windowAt n best|+core n^3 := by
  let D := {x | ∃ s, optimal n s ∧ x = |s-windowAt n best|}
  have hn : D.Nonempty := by
    obtain ⟨s,h⟩ := optimal_exists n
    exact ⟨_,s,h,rfl⟩
  have hb : BddAbove D := by
    refine ⟨1+|windowAt n best|,?_⟩
    rintro x ⟨s,hs,rfl⟩
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hs.1.1];exact hs.1.2) le_rfl)
  obtain ⟨x,⟨s,hs,hx⟩,ht⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup D) (pow_pos (core_pos n) 3))
  refine ⟨s,hs,fun t hh => ?_⟩
  have hu : |t-windowAt n best| ≤ sSup D := le_csSup hb ⟨t,hh,rfl⟩
  linarith only [hx,ht,hu]

/-- Every physical optimizer, including all choices in any finite tie, lies
in this inverse-length window centered at the common two-term schedule. -/
theorem optimizer_rate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s, optimal n s →
    |s-windowAt n best| ≤ C/N n := by
  choose S hs ht using almost_farthest
  obtain ⟨C,hC,h⟩ := time_error (Eventually.of_forall hs)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h] with n hn s hi
  have he : core n^3 = 1/N n :=
    (eq_div_iff (size_pos _).ne').mpr (by rw [mul_comm,core_cube])
  rw [div_eq_mul_one_div,← he]
  linarith only [hn,ht n s hi]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
