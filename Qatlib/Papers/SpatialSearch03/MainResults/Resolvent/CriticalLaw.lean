/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ScaleShift
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PoleShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The asymptotic critical pair and the actual transition amplitude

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


/-- Quantified form of the displayed leading terms (93)–(99).
The same physical pair works for all marked vertices. The sine error
is uniform on bounded intervals of the dimensionless time τ. -/
def CriticalLaw (n d : ℕ) [NeZero n] (J η : ℝ) : Prop :=
  let γ := continuum d
  let T := Real.sqrt ((n:ℝ)^d * J) / γ
  0 < J ∧ 0 < γ ∧
  ∃ E₀ E₁ : ℝ, E₀ < 0 ∧ 0 < E₁ ∧
    |E₀ * T + 1| ≤ η ∧ |E₁ * T - 1| ≤ η ∧
    |γ^2 * deriv (secular γ n d) E₀ / J - 2| ≤ η ∧
    |γ^2 * deriv (secular γ n d) E₁ / J - 2| ≤ η ∧
    (∀ w : V n d, ∃ i j, i ≠ j ∧ level γ w i = E₀ ∧ level γ w j = E₁ ∧
      (∀ l, l ≠ i → l ≠ j → E₁ < level γ w l) ∧
      |mass γ w i - 1/2| ≤ η ∧ |mass γ w j - 1/2| ≤ η) ∧
    ∀ (w : V n d) (τ : ℝ),
      |‖signal γ w (τ * T)‖ / (γ / Real.sqrt J) - (|Real.sin τ|)| ≤ η * (1 + |τ|)

variable {J ε η : ℝ}

/-- Full finite form, valid at any size satisfying explicit moment and separation bounds. -/
theorem Fine.critical_law (a : Fine n d (continuum d) ε) (hn : 1 < n) (hd : 0 < d)
    (hj : 0 < J) (he : |J - latSum2 n d| ≤ ε * latSum2 n d)
    (hh : 146*ε ≤ 1) (hη : 2280*ε ≤ η) : CriticalLaw n d J η := by
  let γ := continuum d
  have hp := a.small
  have hg : 0 < γ := a.rate
  obtain ⟨x,y,b⟩ := a.central
  obtain ⟨hx,hy,hf,hg'⟩ := b
  have h₀ : |-x| * width n d ≤ 4 := by rw [abs_neg,abs_of_pos hx.pos];linarith [hx.upper]
  have h₁ : |y| * width n d ≤ 4 := by rw [abs_of_pos hy.pos];linarith [hy.upper]
  have h₀' := neg_ne_zero.mpr hx.pos.ne'
  have hf' : secular γ n d (γ*(-x)) = 1 := by rw [mul_neg];exact hf
  let T := Real.sqrt ((n:ℝ)^d * J) / γ
  refine ⟨hj,hg,-(γ*x),γ*y,neg_neg_of_pos (mul_pos hg hx.pos),mul_pos hg hy.pos,?_,?_,?_,?_,?_,?_⟩
  · have h := a.energy_prediction hn hd hj he h₀ h₀' hf'
    rw [abs_neg,abs_of_pos hx.pos] at h
    change |-(γ*x) * T + 1| ≤ η
    rw [show -(γ*x) * T + 1 = -(x * Real.sqrt ((n:ℝ)^d*J) - 1) by
      unfold T;field_simp;ring,abs_neg]
    linarith only [hp,hη,h]
  · have h := a.energy_prediction hn hd hj he h₁ hy.pos.ne' hg'
    rw [abs_of_pos hy.pos] at h
    change |γ*y * T - 1| ≤ η
    rw [show γ*y * T = y * Real.sqrt ((n:ℝ)^d*J) by unfold T;field_simp]
    linarith only [hp,hη,h]
  · rw [← mul_neg]
    exact (a.derivative_prediction hn hd hj he hh h₀ h₀' hf').trans hη
  · exact (a.derivative_prediction hn hd hj he hh h₁ hy.pos.ne' hg').trans hη
  · intro w
    obtain ⟨i,j,hi,hj,hl,h⟩ := a.ordered ⟨hx,hy,hf,hg'⟩ w
    refine ⟨i,j,hi,hj,hl,h,?_,?_⟩
    · exact (a.mass_error (w:=w) (i:=i) h₀ h₀' hf'
        (by rw [mul_neg];exact hj)).trans (by linarith)
    · exact (a.mass_error h₁ hy.pos.ne' hg' hl).trans (by linarith)
  · intro w τ
    rw [← mul_div_assoc]
    refine (a.prediction hn hd hj he w τ).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hη (abs_nonneg τ),
      mul_nonneg hp (abs_nonneg τ)]

/-- A relative approximation to S₂,d supplies all the promised asymptotic
laws once the continuum center is separated from the nonzero modes. -/
theorem Leading.law {L : ℕ → ℝ} (h : Leading d L) (hd : 4 ≤ d)
    (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], CriticalLaw n d (L n) η := by
  let ε := min (1/146) (η/2280)
  have hp : 0 < ε := by unfold ε;positivity
  have h1 : ε ≤ 1/146 := min_le_left _ _
  have h2 : ε ≤ η/2280 := min_le_right _ _
  obtain ⟨m,hm⟩ := h ε hp
  obtain ⟨k,hk⟩ := fine_center d hd hp (by linarith)
  refine ⟨max 2 (max m k),?_⟩
  intro n hn inst
  obtain ⟨hj,he⟩ := hm n (by omega)
  exact (hk n (by omega)).critical_law (by omega) (by omega) hj he (by linarith) (by linarith)

/-- The actual roots, their derivatives and the transition amplitude at
γ = I₁,d with J = I₂,d, as in (93)–(96). -/
theorem high_critical_law (d : ℕ) (hd : 5 ≤ d) (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], CriticalLaw n d (continuumSecond d) η :=
  (leading_high d hd).law (by omega) he

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
