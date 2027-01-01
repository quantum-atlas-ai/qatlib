/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushOrdinary
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushOptimizerRate
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Precision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The corrected two-term law for the actual minimum in equation (47)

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

/-- Two coefficients and an inverse-leaf-count remainder, with all
quantifiers over the original finite, optimized bush gap. -/
def Law (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |bushGap n-a/(n:ℝ)^(1/3:ℝ)-b/(n:ℝ)^(2/3:ℝ)| ≤ C/(n:ℝ)

private theorem restore (hn : 1 ≤ n) (hC : 0 < C)
    (h : |x/core n-(a+core n*b)| ≤ C*core n^2) :
    |x-a/(n:ℝ)^(1/3:ℝ)-b/(n:ℝ)^(2/3:ℝ)| ≤ (C+|a|+2* |b|)/(n:ℝ) := by
  let u := leafUnit n-core n
  let v := leafUnit n^2-core n^2
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd := core_pos n
  have ht : (n:ℝ)*core n^3 ≤ 1 := by
    have he := core_cube n
    rw [N] at he
    linarith only [he,pow_pos hd 3]
  have hh : |x-a*core n-b*core n^2| ≤ C*core n^3 := by
    have hv := mul_le_mul_of_nonneg_left h hd.le
    rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd] at hv
    have he : core n*(x/core n-(a+core n*b)) = x-a*core n-b*core n^2 := by
      rw [mul_sub,mul_div_cancel₀ _ hd.ne'];ring
    rw [he] at hv
    linarith only [hv]
  have hx : |a*u| * (n:ℝ) ≤ |a| := by
    rw [abs_mul,abs_of_nonneg (leaf_difference hn).1,mul_assoc,mul_comm _ (n:ℝ)]
    exact mul_le_of_le_one_right (abs_nonneg _) (leaf_difference hn).2
  have hy : |b*v| * (n:ℝ) ≤ 2* |b| := by
    rw [abs_mul,abs_of_nonneg (leaf_square hn).1,mul_assoc,mul_comm _ (n:ℝ),mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (leaf_square hn).2 (abs_nonneg _)
  obtain ⟨h₁,h₂⟩ := leaf_terms n a b
  rw [h₁,h₂,show x-a*leafUnit n-b*leafUnit n^2 =
    x-a*core n-b*core n^2-a*u-b*v by unfold u v;ring,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) hp.le).trans ?_
  linarith only [hx,hy,mul_le_mul_of_nonneg_right hh hp.le,mul_le_mul_of_nonneg_left ht hC.le]

/-- Existence of the second coefficient with the stated order of the remainder,
using the exact variational leading coefficient. -/
theorem two_term : Law leading nextGap := by
  obtain ⟨C,hC,hh⟩ := optimized
  refine ⟨C+|leading|+2* |nextGap|,by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with n h hn
  exact restore hn hC h

/-- A subtracted and rescaled limit identifying the second coefficient uniquely. -/
theorem coefficient_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*bushGap n-(n:ℝ)^(1/3:ℝ)*leading)
      atTop (𝓝 nextGap) := by
  obtain ⟨_,_,h⟩ := two_term
  exact (necessary h).2

/-- Exact identification of both coefficients. Changing the second coefficient
cannot repair an inaccurate leading decimal. -/
theorem law_iff : Law a b ↔ a = leading ∧ b = nextGap := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨rfl,ht⟩ := necessary h
    exact ⟨rfl,tendsto_nhds_unique ht coefficient_limit⟩
  rintro ⟨rfl,rfl⟩
  exact two_term

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
