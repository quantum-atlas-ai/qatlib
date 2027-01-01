/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTwoTerm
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equation (47) with the exact leading coefficient and the optimized time correction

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
open Bifurcation
variable {W V : ℝ → ℝ → ℝ}

/-- The common two-term schedule in the paper's leaf-count convention. -/
theorem leaf_optimizer :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s, optimal n s →
      |s-critical-best/(n:ℝ)^(2/3:ℝ)| ≤ C/(n:ℝ) := by
  obtain ⟨C,hC,h⟩ := optimizer_rate
  refine ⟨C+2* |best|,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hi s hs
  have hp : 0 < (n:ℝ) := by exact_mod_cast hi
  have ht := (hn s hs).trans (div_le_div_of_nonneg_left hC.le hp
    (le_add_of_nonneg_right zero_le_one))
  have hv : |best*(leafUnit n^2-core n^2)| ≤ 2* |best|/(n:ℝ) := by
    rw [le_div_iff₀ hp,abs_mul,abs_of_nonneg (leaf_square hi).1,
      mul_assoc,mul_comm _ (n:ℝ),mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (leaf_square hi).2 (abs_nonneg _)
  rw [(leaf_terms n 0 best).2,show s-critical-best*leafUnit n^2 =
    s-windowAt n best-best*(leafUnit n^2-core n^2) by rw [windowAt,Oscillator.mesh];ring,add_div]
  exact (abs_sub _ _).trans (add_le_add ht hv)

/-- The optimized gap admits exactly one pair of coefficients with an
inverse-size error. The displayed four-place decimal cannot be exact. -/
theorem equation_47 :
    leading ∈ Set.Icc (0.578262473510:ℝ) 0.578262473750 ∧
    (∀ a b : ℝ, Law a b ↔ a = leading ∧ b = nextGap) ∧
    (∀ b : ℝ, ¬ Law 0.5782 b) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |bushGap n-leading/(n:ℝ)^(1/3:ℝ)-nextGap/(n:ℝ)^(2/3:ℝ)| ≤ C/(n:ℝ)) ∧
    best ∈ Set.Ioo (-0.093038:ℝ) (-0.092945) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s, optimal n s →
      |s-critical-best/(n:ℝ)^(2/3:ℝ)| ≤ C/(n:ℝ)) := by
  refine ⟨SectionTest.leading_interval,fun _ _ => law_iff,?_,two_term,
    SectionTest.optimizer_offset best_value,leaf_optimizer⟩
  intro b hb
  linarith only [(law_iff.mp hb).1,SectionTest.leading_interval.1]

/-- The inverse-size error in standard asymptotic notation. -/
theorem inverse_remainder :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => bushGap n-leading/(n:ℝ)^(1/3:ℝ)-nextGap/(n:ℝ)^(2/3:ℝ))
      (fun n => 1/(n:ℝ)) := by
  obtain ⟨C,_,h⟩ := two_term
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)),
    mul_one_div]
  exact hn

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
